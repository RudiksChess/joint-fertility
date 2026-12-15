import Joint.Balance

/-! Pocas preimágenes para la liebre obligan a muchos descensos. -/
namespace Joint
open Fertility List Mode
noncomputable section
local notation "H" => score hare
local notation "C" => forest H 2
variable {w a b u v : Word} {m x : Nat}

private theorem subset_below {b : Nat} (h : Below u b) (h' : ∀ x ∈ v, x ∈ u) :
    Below v b := fun x hx => h x (h' x hx)

private theorem hnode (p : 0 < H u) (q : 0 < H v) (l : Below u m)
    (r : Below v (m+1)) : 0 < H (u ++ v ++ [m]) := by
  obtain ⟨a,ha⟩ := positive.mp p
  obtain ⟨b,hb⟩ := positive.mp q
  exact positive.mpr ⟨_,Pass.node ha hb l r⟩

private theorem drop_first (p : Pass hare a w) : 0 < H w.tail := by
  induction p with
  | nil => rw [tail_nil, empty]; decide
  | @node i j u v y pu pv l r ih ig =>
    by_cases hu : u = []
    · subst u; rw [nil_append]
      by_cases hv : v = []
      · subst v; simp [empty]
      rw [tail_append_of_ne_nil hv]
      simpa using hnode (u:=[]) (m:=y) (by rw [empty]; decide) ig
        (by simp [Below]) (subset_below r (fun _ h => mem_of_mem_tail h))
    rw [tail_append_of_ne_nil (by simp [hu]),tail_append_of_ne_nil hu]
    exact hnode ih (positive.mpr ⟨_,pv⟩) (subset_below l (fun _ h => mem_of_mem_tail h)) r

private theorem merge_aux (p : Pass hare a w) (hu : 0 < H u)
    (hw : w ≠ []) (hl : ∀ y t, w = y::t → Below u (y+1)) : 0 < H (u ++ w) := by
  induction p with
  | nil => contradiction
  | @node i j v z y pv pz l r ih ig =>
    have left := positive.mpr ⟨_,pv⟩
    have right := positive.mpr ⟨_,pz⟩
    cases v with
    | cons d ds =>
      have le : Below u (d+1) := hl d _ rfl
      have hd : d < y := l d (by simp)
      rw [← append_assoc,← append_assoc]
      exact hnode (ih (by simp) (fun q s e => by cases e; exact le)) right
        (below_append.mpr ⟨below_mono le hd,l⟩) r
    | nil =>
      rw [nil_append] at hl ⊢
      cases z with
      | cons d ds =>
        have le : Below u (d+1) := hl d _ rfl
        have hd : d < y+1 := r d (by simp)
        rw [← append_assoc]
        simpa only [nil_append] using hnode left (ig (by simp) (fun q s e => by cases e; exact le))
          l (below_append.mpr ⟨below_mono le hd,r⟩)
      | nil =>
        simp only [nil_append] at hl ⊢
        exact hnode left hu l (hl y [] rfl)

theorem descend (ha : 0 < H a) (hb : 0 < H b) (h : H (a ++ b) = 0) :
    edge a b = -1 := by
  obtain ⟨i,pi⟩ := positive.mp ha
  obtain ⟨j,pj⟩ := positive.mp hb
  cases b with
  | nil => simp at h; omega
  | cons y ys =>
    cases pi with
    | nil => simp at h; omega
    | @node p q u v x _ _ l r =>
      rw [edge_pair]
      have hx : y < x := by
        apply Classical.byContradiction; intro hn
        have hxy : x ≤ y := by omega
        have le : Below (u ++ v ++ [x]) (y+1) := by
          rw [below_append,below_append]
          exact ⟨⟨below_mono (b:=x) l (by omega), below_mono (b:=x+1) r (by omega)⟩,
            by simp [Below]; omega⟩
        have := merge_aux pj ha (by simp) (fun d t e => by cases e; exact le)
        omega
      simp [cmp,hx,Nat.not_lt.mpr (Nat.le_of_lt hx)]

private theorem cut_exists {F G : Score} (h : 0 < cuts F G a w) :
    ∃ u v, w = u ++ v ∧ 0 < F (a ++ u) ∧ 0 < G v := by
  induction w generalizing a with
  | nil =>
    rw [cuts] at h
    exact ⟨[],[],rfl,by simpa using (Nat.pos_of_mul_pos_right h),(Nat.pos_of_mul_pos_left h)⟩
  | cons x xs ih =>
    rw [cuts] at h
    by_cases h0 : 0 < F a * G (x::xs)
    · exact ⟨[],_,rfl,by simpa using Nat.pos_of_mul_pos_right h0,Nat.pos_of_mul_pos_left h0⟩
    obtain ⟨u,v,e,p,q⟩ := ih (a:=a ++ [x]) (by omega)
    exact ⟨x::u,v,by rw [e]; rfl,by simpa using p,q⟩

private theorem cut_le {F G : Score} (a u v : Word) :
    cuts F G (a ++ u) v ≤ cuts F G a (u ++ v) := by
  induction u generalizing a with
  | nil => simp
  | cons y ys ih =>
    rw [cons_append,cuts]
    exact Nat.le_trans (by simpa using ih (a ++ [y])) (Nat.le_add_left _ _)

private theorem weight (F G : Score) (u v : Word) :
    F u * G v ≤ cuts F G [] (u ++ v) := by
  have e := cut_le (F:=F) (G:=G) [] u v
  rw [nil_append] at e
  apply Nat.le_trans _ e
  cases v <;> rw [cuts] <;> omega

private theorem both_ends (F G : Score) (hn : w ≠ []) :
    F [] * G w + F w * G [] ≤ cuts F G [] w := by
  cases w with
  | nil => contradiction
  | cons x xs =>
    have h := cut_le (F:=F) (G:=G) [x] xs []
    rw [append_nil,cuts,singleton_append] at h
    rw [cuts,nil_append]
    omega

private theorem d_ends (hw : w ≠ []) : 2 * H w ≤ D H w := by
  have h := both_ends H H hw
  rw [empty,Nat.one_mul,Nat.mul_one] at h
  unfold D; omega

private theorem c_ends (hw : w ≠ []) : D H w + H w ≤ C w := by
  have h := both_ends H (D H) hw
  rw [empty,Nat.one_mul, show D H [] = 1 by simp [D,cuts,empty],Nat.mul_one] at h
  exact h

private theorem c_interior (v : Word) (hu : u ≠ []) :
    D H (u ++ v) + H u * D H v ≤ C (u ++ v) := by
  cases u with
  | nil => contradiction
  | cons y ys =>
    have hl := cut_le (F:=H) (G:=D H) [y] ys v
    rw [singleton_append] at hl
    change _ ≤ cuts H (D H) [] (y::(ys ++ v))
    rw [cuts,empty,Nat.one_mul,nil_append]
    rw [cons_append]
    apply Nat.add_le_add_left
    apply Nat.le_trans _ hl
    cases v <;> rw [cuts] <;> omega

private theorem impossible_child (hp : 0 < H w) (hl : 2 ≤ w.length) :
    4 ≤ C w := by
  cases w with
  | nil => simp at hl
  | cons x xs =>
    have hn : xs ≠ [] := by intro e; simp [e] at hl
    obtain ⟨i,p⟩ := positive.mp hp
    have q : 0 < H xs := drop_first p
    have e := d_ends hn
    have d := d_ends (show x::xs ≠ [] by simp)
    have h := c_interior xs (show [x] ≠ [] by simp)
    rw [one_score (rules hare (k:=2) (by decide)),Nat.one_mul,singleton_append] at h
    omega

private theorem triple_weight (hu : u ≠ []) (hv : v ≠ []) :
    3 * (H u * H v) ≤ C (u ++ v) := by
  have a : H u * H v ≤ D H (u ++ v) := weight H H _ _
  have b := Nat.mul_le_mul_left (H u) (d_ends hv)
  rw [← Nat.mul_assoc,Nat.mul_comm (H u) 2,Nat.mul_assoc] at b
  have := c_interior v hu
  omega

private theorem pair_pos (h : 0 < D H w) :
    ∃ u v, w = u ++ v ∧ 0 < H u ∧ 0 < H v := by
  simpa using cut_exists h

private theorem nonempty_parts (hz : H (u ++ v) = 0) (hu : 0 < H u) (hv : 0 < H v) :
    u ≠ [] ∧ v ≠ [] := by
  constructor <;> intro e <;> simp [e] at hz <;> omega

private theorem bound_left (h : Bounded 2 (u ++ v)) : Bounded 2 u := by
  intro x
  have := h x
  rw [count_append] at this; omega
private theorem bound_right (h : Bounded 2 (u ++ v)) : Bounded 2 v := by
  intro x
  have := h x
  rw [count_append] at this; omega

private theorem mul_small {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (h : a*b ≤ 3) : a ≤ 3 ∧ b ≤ 3 ∧ (a = 1 ∨ b = 1) := by
  have h1 := Nat.mul_le_mul_left a hb
  have h2 := Nat.mul_le_mul_right b ha
  rw [Nat.mul_one] at h1
  rw [Nat.one_mul] at h2
  refine ⟨by omega,by omega,?_⟩
  by_cases h' : a = 1
  · exact Or.inl h'
  by_cases h'' : b = 1
  · exact Or.inr h''
  have := Nat.mul_le_mul (show 2 ≤ a by omega) (show 2 ≤ b by omega)
  omega

def Small (w : Word) := bal w ≤ 1 ∧ (H w = 1 → bal w ≤ 0)

private theorem combine (hu : Small u) (hv : Small v)
    (pu : 0 < H u) (pv : 0 < H v) (hs : H u * H v ≤ 3) :
    bal u + bal v ≤ 1 ∧ (H u * H v ≤ 1 → bal u + bal v ≤ 0) := by
  have := (mul_small pu pv hs).2.2
  unfold Small at hu hv
  constructor
  · omega
  intro h
  have h1 := Nat.mul_le_mul_left (H u) pv
  have h2 := Nat.mul_le_mul_right (H v) pu
  rw [Nat.mul_one] at h1
  rw [Nat.one_mul] at h2
  omega

private def IH (w : Word) := ∀ t : Word, t.length ≤ w.length → Bounded 2 t →
  0 < H t → H t ≤ 3 → Small t

private theorem one_root (hl : Below w m) (bd : Bounded 2 w) (ih : IH w)
    (hp : 0 < H (w ++ [m])) (hs : H (w ++ [m]) ≤ 3) : Small (w ++ [m]) := by
  unfold Small
  have e : H (w ++ [m]) = D H w := binary hare _ _ hl
  rw [e] at hp hs ⊢
  by_cases n : w = []
  · subst w; simp [bal]
  rw [bal_last hl n]
  by_cases hz : H w = 0
  · obtain ⟨a,b,rfl,pa,pb⟩ := pair_pos hp
    have h : H a * H b ≤ D H (a ++ b) := weight H H _ _
    obtain ⟨sa,sb,_⟩ := mul_small pa pb (Nat.le_trans h hs)
    have ha := ih a (by simp) (bound_left bd) pa sa
    have hb := ih b (by simp) (bound_right bd) pb sb
    have := combine ha hb pa pb (Nat.le_trans h hs)
    rw [bal_join,descend pa pb hz]
    omega
  · have := d_ends n
    have := (ih w (Nat.le_refl _) bd (by omega) (by omega)).2 (by omega)
    omega

private theorem three_pieces (bd : Bounded 2 w) (ih : IH w)
    (hp : 0 < C w) (hs : C w ≤ 3) (hz : D H w = 0) :
    bal w ≤ -1 ∧ (C w = 1 → bal w ≤ -2) := by
  have hp' : 0 < cuts H (D H) [] w := hp
  obtain ⟨a,t,rfl,pa,pt⟩ := cut_exists hp'
  rw [nil_append] at pa
  obtain ⟨b,c,rfl,pb,pc⟩ := pair_pos pt
  have ab : H (a ++ b) * H c ≤ D H (a ++ b ++ c) := weight H H _ _
  rw [append_assoc,hz] at ab
  have bc : H a * H (b ++ c) ≤ D H (a ++ (b ++ c)) := weight H H _ _
  rw [hz] at bc
  have z1 : H (a ++ b) = 0 := by
    by_cases h : H (a ++ b) = 0
    · exact h
    have := Nat.mul_pos (Nat.pos_of_ne_zero h) pc; omega
  have z2 : H (b ++ c) = 0 := by
    by_cases h : H (b ++ c) = 0
    · exact h
    have := Nat.mul_pos pa (Nat.pos_of_ne_zero h); omega
  have h1 : H a * D H (b ++ c) ≤ C (a ++ (b ++ c)) := weight H (D H) _ _
  have h2 : H b * H c ≤ D H (b ++ c) := weight H H _ _
  have h3 := Nat.le_trans (Nat.mul_le_mul_left (H a) h2) h1
  have h4 := Nat.le_trans h3 hs
  obtain ⟨sa,sbc,op⟩ := mul_small pa (Nat.mul_pos pb pc) h4
  obtain ⟨sb,sc,_⟩ := mul_small pb pc sbc
  have ha := ih a (by simp) (bound_left bd) pa sa
  have hb := ih b (by simp; omega) (bound_left (bound_right bd)) pb sb
  have hc := ih c (by simp; omega) (bound_right (bound_right bd)) pc sc
  have comb := combine hb hc pb pc sbc
  have h5 := Nat.mul_le_mul_left (H a) (Nat.mul_pos pb pc)
  have h6 := Nat.mul_le_mul_right (H b * H c) pa
  rw [Nat.mul_one] at h5
  rw [Nat.one_mul] at h6
  have nb := (nonempty_parts z2 pb pc).1
  have he : edge a (b ++ c) = -1 := by
    have := descend pa pb z1
    cases b with
    | nil => contradiction
    | cons => simpa [edge] using this
  rw [bal_join,he,bal_join,descend pb pc z2]
  unfold Small at ha
  omega

private theorem double_core (bd : Bounded 2 w) (ih : IH w)
    (hp : 0 < C w) (hs : C w ≤ 3) (hl : 2 ≤ w.length) :
    bal w ≤ -1 ∧ (C w = 1 → bal w ≤ -2) := by
  by_cases hz : D H w = 0
  · exact three_pieces bd ih hp hs hz
  have h0 : H w = 0 := by
    by_cases h : H w = 0
    · exact h
    have := impossible_child (Nat.pos_of_ne_zero h) hl; omega
  obtain ⟨a,b,rfl,pa,pb⟩ := pair_pos (Nat.pos_of_ne_zero hz)
  obtain ⟨na,nb⟩ := nonempty_parts h0 pa pb
  have wh := triple_weight na nb
  have prod := Nat.mul_pos pa pb
  obtain ⟨sa,sb,_⟩ := mul_small pa pb (by omega)
  have ha := ih a (by simp) (bound_left bd) pa sa
  have hb := ih b (by simp) (bound_right bd) pb sb
  have := (combine ha hb pa pb (by omega)).2 (by omega)
  rw [bal_join,descend pa pb h0]
  omega

/-- A positive hare target ends with every occurrence of its maximum. -/
private theorem decompose (hp : 0 < H (w ++ [m])) (bd : Bounded 2 (w ++ [m])) :
    Below w m ∨ ∃ t, w = t ++ [m] ∧ Below t m := by
  obtain ⟨i,hi⟩ := positive.mp hp
  obtain ⟨_,_,a,b,_,rfl,_,pb,l,r⟩ := invert hi
  change Below a m at l
  change Below b (m+1) at r
  by_cases hm : m ∈ b
  · right
    cases pb with
    | nil => contradiction
    | @node p q u v y _ _ l' r' =>
      have ey : y = m := by
        have hy := r y (by simp)
        simp only [mem_append,mem_singleton] at hm
        change Below u y at l'
        change Below v (y+1) at r'
        rcases hm with (hu|hv)|e
        · have := l' m hu; omega
        · have := r' m hv; omega
        · omega
      subst y
      refine ⟨a ++ (u ++ v),by simp,below_append.mpr ⟨l,?_⟩⟩
      have hh := bd m
      simp only [count_append,count_singleton_self] at hh
      intro x hx
      have := r x (mem_append_left _ hx)
      have hn : x ≠ m := by
        intro e; subst x
        have hpos := count_pos_iff.mpr hx
        rw [count_append] at hpos
        omega
      omega
  left
  apply below_append.mpr
  refine ⟨l,fun x hx => ?_⟩
  have := r x hx
  have hn : x ≠ m := fun e => hm (e ▸ hx)
  omega

private theorem same_last (w : Word) (m : Nat) :
    bal (w ++ [m] ++ [m]) = bal (w ++ [m]) := by
  rw [bal_join,edge_pair]; simp [bal,cmp]

private theorem twice (h : Below w m) : H (w ++ [m] ++ [m]) = C w := by
  simpa [replicate_succ,append_assoc] using hare_root 2 h

theorem hare_small (w : Word) (bd : Bounded 2 w) (hp : 0 < H w) (hs : H w ≤ 3) :
    Small w := by
  induction w using (measure (fun z : Word => z.length)).wf.induction with
  | h w ih =>
    have ih : ∀ a : Word, a.length < w.length → Bounded 2 a → 0 < H a → H a ≤ 3 → Small a := ih
    obtain rfl | ⟨u,y,e⟩ := eq_nil_or_concat w
    · simp [Small,bal]
    rw [concat_eq_append] at e
    subst w
    rcases decompose hp bd with l | ⟨t,rfl,l⟩
    · apply one_root l (bound_left bd) _ hp hs
      intro a ha
      exact ih a (by simp; omega)
    rw [twice l] at hp hs
    unfold Small
    rw [same_last,twice l]
    by_cases len : 2 ≤ t.length
    · have hi : IH t := by
        intro a ha
        exact ih a (by simp; omega)
      have := double_core (bound_left (bound_left bd)) hi hp hs len
      rw [bal_last l (by intro e; simp [e] at len)]
      omega
    cases t with
    | nil => simp [bal]
    | cons x xs =>
      have e : xs = [] := by apply eq_nil_of_length_eq_zero; rw [length_cons] at len; omega
      subst xs
      have := c_ends (show [x] ≠ [] by simp)
      have := d_ends (show [x] ≠ [] by simp)
      have he : H [x] = 1 := one_score (rules hare (k:=2) (by decide)) _
      rw [bal_last l (by simp),bal]
      omega

theorem hare_uniform (h : Uniform 2 w) (hp : 0 < H w) (hs : H w ≤ 3) :
    bal w ≤ 0 := by
  have bd : Bounded 2 w := fun x => by have := h x; omega
  obtain rfl | ⟨u,y,e⟩ := eq_nil_or_concat w
  · decide
  rw [concat_eq_append] at e
  subst w
  rcases decompose hp bd with l | ⟨t,rfl,l⟩
  · have hn : y ∉ u := fun hm => Nat.lt_irrefl _ (l y hm)
    have := h y
    simp [count_append,count_eq_zero_of_not_mem hn] at this
  rw [same_last]
  by_cases n : t = []
  · subst t; simp [bal]
  have len : 2 ≤ t.length := by
    obtain ⟨x,hx⟩ := exists_mem_of_ne_nil t n
    have hy := l x hx
    have := h x
    simp only [count_append,count_eq_zero_of_not_mem (show x ∉ [y] by simp [Nat.ne_of_lt hy])] at this
    have := count_pos_iff.mpr hx
    have : count x t ≤ t.length := count_le_length
    omega
  rw [twice l] at hp hs
  have hi : IH t := fun a _ => hare_small a
  have := double_core (bound_left (bound_left bd)) hi hp hs len
  rw [bal_last l n]
  omega
end
end Joint
