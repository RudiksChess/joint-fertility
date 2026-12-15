import Joint.Cuts

/-! Balance de ascensos y descensos. El caso de igualdad en la tortuga
determina el corte sin necesidad de contar todas las preimágenes. -/
namespace Joint
open Fertility List Mode
variable {u v w a b : Word} {x m : Nat} {s : Mode}

theorem positive : 0 < score s w ↔ ∃ i, Pass s i w := by
  obtain ⟨l,_,he,h⟩ := counts s w
  rw [← he, length_pos_iff]
  simp only [← h]
  exact ⟨exists_mem_of_ne_nil _, fun ⟨_,hm⟩ e => by simp [e] at hm⟩

def cmp (x y : Nat) : Int := if x < y then 1 else if y < x then -1 else 0

def bal : Word → Int
  | [] | [_] => 0
  | x::y::xs => cmp x y + bal (y::xs)

def edge (a b : Word) : Int :=
  match a.getLast?, b.head? with
  | some x, some y => cmp x y
  | _, _ => 0

@[simp] theorem edge_nil (w : Word) : edge w [] = 0 := by
  simp [edge]
@[simp] theorem nil_edge (w : Word) : edge [] w = 0 := by simp [edge]
@[simp] theorem edge_pair (u v : Word) (x y : Nat) :
    edge (u ++ [x]) (y::v) = cmp x y := by simp [edge,getLast?_append]

theorem bal_join (u v : Word) : bal (u ++ v) = bal u + bal v + edge u v := by
  induction u with
  | nil => simp [bal]
  | cons x xs ih =>
    cases xs with
    | nil => cases v <;> simp [edge, bal, Int.add_comm]
    | cons y ys =>
      have he : edge (x::y::ys) v = edge (y::ys) v := by simp [edge]
      simp only [cons_append,bal,he] at ih ⊢
      omega

theorem bal_last (h : Below u m) (n : u ≠ []) : bal (u ++ [m]) = bal u + 1 := by
  obtain rfl | ⟨t,y,e⟩ := eq_nil_or_concat u
  · contradiction
  rw [concat_eq_append] at e
  subst u
  have hy := h y (by simp)
  rw [bal_join,edge_pair]
  simp [bal,cmp,hy]

theorem edge_low (u v : Word) : -1 ≤ edge u v := by
  unfold edge
  split
  · unfold cmp; split <;> first | omega | split <;> omega
  · decide

def TightPrefix (w : Word) : Prop := ∀ a b, w = a ++ b → bal a ≤ 0

private theorem end_prefix {p : Word} (h : TightPrefix p)
    (he : bal (p ++ [m]) = 0) : TightPrefix (p ++ [m]) := by
  intro a b e
  cases eq_nil_or_concat b with
  | inl hb => subst b; simp at e; rw [← e, he]; decide
  | inr hb =>
    obtain ⟨t,y,rfl⟩ := hb
    rw [concat_eq_append,← append_assoc] at e
    exact h a t (append_inj' e rfl).1

private theorem tight_right (hu : TightPrefix u) (hv : TightPrefix v)
    (h : bal u = 0) (e : edge u v = -1) :
    TightPrefix (u ++ v) ∧ ∀ a b, u ++ v = a ++ b → bal a = 0 → a <+: u := by
  have aux (a b : Word) (he : u ++ v = a ++ b) : (a <+: u ∧ bal a ≤ 0) ∨ bal a < 0 := by
    rcases append_eq_append_iff.mp he with ⟨t,rfl,rfl⟩ | ⟨t,rfl,_⟩
    · cases t with
      | nil => exact .inl (by simp [h])
      | cons y t =>
        have he' : edge u (y::t) = -1 := by simpa [edge] using e
        have := hv (y::t) b rfl
        right; rw [bal_join,he',h]; omega
    · exact .inl ⟨prefix_append _ _,hu _ _ rfl⟩
  exact ⟨fun a b he => (aux a b he).elim And.right Int.le_of_lt,
    fun a b he ha => (aux a b he).elim And.left (fun hn => by omega)⟩

/-- In a balanced output the left part is its longest proper balanced prefix. -/
def LastZero (w u : Word) : Prop :=
  bal u = 0 ∧ ∀ a b, w = a ++ b → bal a = 0 → a <+: u

private theorem stepT (hu : 0 ≤ bal u) (hv : 0 ≤ bal v)
    (tu : bal u = 0 → TightPrefix u) (tv : bal v = 0 → TightPrefix v)
    (lu : Below u (m+1)) (lv : Below v m) :
    0 ≤ bal (u ++ v ++ [m]) ∧ (bal (u ++ v ++ [m]) = 0 →
      TightPrefix (u ++ v ++ [m]) ∧ LastZero (u ++ v) u ∧ bal v = 0) := by
  by_cases n : v = []
  · subst v; simp only [append_nil]
    have le : bal u ≤ bal (u ++ [m]) := by
      rw [bal_join]; simp only [bal,Int.add_zero]
      rcases eq_nil_or_concat u with rfl | ⟨a,y,hy⟩
      · simp
      rw [concat_eq_append] at hy
      subst u
      have := lu y (by simp)
      rw [edge_pair]; unfold cmp; split <;> first | omega | split <;> omega
    refine ⟨by omega,fun h => ⟨end_prefix (tu (by omega)) h,
      ⟨by omega,fun a b he _ => by rw [he]; exact prefix_append _ _⟩,rfl⟩⟩
  have e : bal (u ++ v ++ [m]) = bal u + bal v + edge u v + 1 := by
    have ev : edge (u ++ v) [m] = edge v [m] := by
      obtain rfl | ⟨p,y,hy⟩ := eq_nil_or_concat v
      · contradiction
      rw [concat_eq_append] at hy
      rw [hy,← append_assoc,edge_pair,edge_pair]
    have h := bal_last lv n
    rw [bal_join] at h
    rw [bal_join,ev,bal_join]
    omega
  have := edge_low u v
  refine ⟨by omega,fun h => ?_⟩
  obtain ⟨t,f⟩ := tight_right (tu (by omega)) (tv (by omega)) (by omega) (by omega)
  exact ⟨end_prefix t h,⟨by omega,f⟩,by omega⟩

theorem tortoise_bal (p : Pass tortoise a w) :
    0 ≤ bal w ∧ (bal w = 0 → TightPrefix w) := by
  induction p with
  | nil =>
    refine ⟨by decide, ?_⟩
    intro _ a b h
    rw [(append_eq_nil_iff.mp h.symm).1]; decide
  | node _ _ l r ih ig =>
    have e := stepT ih.1 ig.1 ih.2 ig.2 l r
    exact ⟨e.1,fun h => (e.2 h).1⟩

private theorem zero_split (p : Pass tortoise a u) (q : Pass tortoise b v)
    (l : Below u (m+1)) (r : Below v m) (h : bal (u ++ v ++ [m]) = 0) :
    LastZero (u ++ v) u ∧ bal v = 0 :=
  ((stepT (tortoise_bal p).1 (tortoise_bal q).1 (tortoise_bal p).2
    (tortoise_bal q).2 l r).2 h).2

theorem tortoise_unique (p : Pass tortoise a w) (h : bal w = 0)
    (q : Pass tortoise b w) : a = b := by
  induction p generalizing b with
  | nil => exact (eq_nil_of_length_eq_zero q.data.1).symm
  | @node i j u v m pu pv l r ih ig =>
    obtain ⟨a,b,x,y,rfl,e,px,py,l',r'⟩ := invert q
    obtain ⟨hu,hv⟩ := zero_split pu pv l r h
    obtain ⟨hx,_⟩ := zero_split px py l' r' (by rwa [← e])
    have eq : u = x := by
      have a := hx.2 u v e.symm hu.1
      have b := hu.2 x y e hx.1
      have el := Nat.le_antisymm a.length_le b.length_le
      exact (prefix_iff_eq_take.mp a).trans (by rw [el,take_length])
    subst x
    have ey := append_cancel_left e
    subst y
    rw [ih hu.1 px,ig hv py]

theorem tortoise_le_one (h : bal w ≤ 0) : score tortoise w ≤ 1 := by
  by_cases n : 0 < score tortoise w
  · obtain ⟨a,p⟩ := positive.mp n
    have eq := Int.le_antisymm h (tortoise_bal p).1
    have e : score tortoise w = 1 := by
      apply (counts tortoise w).unique
      exact ⟨[a],by simp,rfl,fun b => by
        rw [mem_singleton]; exact ⟨fun h => h.symm ▸ p,fun q => tortoise_unique q eq p⟩⟩
    omega
  omega
end Joint
