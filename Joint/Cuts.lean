import Fertility.Function

/-! Dos copias separadas del máximo. La liebre exige un corte y la tortuga
permite calcular directamente el número de preimágenes. -/
namespace Joint
open Fertility List Mode
noncomputable section
local notation "H" => score hare
local notation "T" => score tortoise
abbrev D (F : Score) := cuts F F []
variable {a b c : Word} {m n : Nat}

theorem suf {x : Word} {s : Mode} (h : Pass s x (a ++ [m] ++ b))
    (hb : Below b m) (ne : b ≠ []) : False := by
  have e := bad s a m b ne hb
  obtain ⟨l,_,hl,hm⟩ := counts s (a ++ [m] ++ b)
  rw [e] at hl
  have hx := (hm x).mpr h
  rw [eq_nil_of_length_eq_zero hl] at hx
  contradiction

theorem hare_gap (a : Word) (hb : Below b m) (ne : b ≠ []) :
    H (a ++ [m] ++ b ++ [m]) = 0 := by
  apply (counts hare _).unique
  refine ⟨[], by simp, rfl, fun x => ⟨by simp, fun h => ?_⟩⟩
  obtain ⟨_,_,p,q,_,e,_,hq,hp,_⟩ := invert h
  rw [append_assoc a] at e
  rcases append_eq_append_iff.mp e with ⟨l,rfl,h'⟩ | ⟨l,_,rfl⟩
  · cases l with
    | nil =>
      simp only [nil_append] at h'
      subst q
      exact (suf (a:=[]) hq hb ne).elim
    | cons y ys =>
      simp at h'
      exact (Nat.lt_irrefl _ (hp m (by simp [h'.1]))).elim
  · rw [← append_assoc] at hq
    exact (suf hq hb ne).elim

theorem tortoise_gap (ha : Below a m) (hb : Below b m) :
    T (a ++ [m] ++ b ++ [m]) = D T a * T b := by
  rw [← show T (a ++ [m]) = D T a from binary tortoise a m ha]
  apply (counts tortoise _).unique
  have inj : ∀ x y u v : Word, Pass tortoise x (a ++ [m]) → Pass tortoise y b →
      Pass tortoise u (a ++ [m]) → Pass tortoise v b →
      x ++ m::y = u ++ m::v → x = u ∧ y = v := by
    intro x y u v hx _ hu _ h
    obtain ⟨e,e'⟩ := append_inj h (hx.data.1.trans hu.data.1.symm)
    exact ⟨e,(cons.inj e').2⟩
  apply ((counts tortoise (a ++ [m])).mul (counts tortoise b)
      (fun x y => x ++ m::y) inj).congr
  intro x
  constructor
  · rintro ⟨l,r,hl,hr,rfl⟩
    exact Pass.node hl hr (below_append.mpr
      ⟨below_mono ha (Nat.le_succ _), by simp [Below,leftBound]⟩) hb
  · intro h
    obtain ⟨l,r,p,q,rfl,e,hl,hr,_,hq⟩ := invert h
    rcases append_eq_append_iff.mp e with ⟨u,rfl,hu⟩ | ⟨u,hu,rfl⟩
    · have hn : u = [] := by
        by_cases h0 : u = []
        · exact h0
        · exact (suf hl (below_append.mp (hu ▸ hb : Below (u ++ q) m)).1 h0).elim
      subst u
      simp at hu hl
      subst q
      exact ⟨l,r,hl,hr,rfl⟩
    · have hn : u = [] := by
        rcases eq_nil_or_concat u with h0 | ⟨t,y,ht⟩
        · exact h0
        rw [concat_eq_append] at ht
        subst u
        rw [← append_assoc] at hu
        have hy : [m] = [y] := (append_inj' hu rfl).2
        simp at hy
        exact (Nat.lt_irrefl _ (hq m (by simp [hy]))).elim
      subst u
      simp at hu hr
      subst p
      exact ⟨l,r,hl,hr,rfl⟩

/-- Basta que el sufijo sea nulo para la letra m concreta. -/
theorem cut_at {F G : Score} (a : Word) (h : ∀ p : Word, G (p ++ [m] ++ b) = 0) :
    cuts F G [] (a ++ [m] ++ b) = cuts F G (a ++ [m]) b := by
  suffices aux : ∀ L u : Word, cuts F G L (u ++ [m] ++ b) =
      cuts F G (L ++ u ++ [m]) b by simpa using aux [] a
  intro L u
  induction u generalizing L with
  | nil =>
    have hz := h []
    simp only [nil_append,singleton_append] at hz ⊢
    rw [cuts,hz,Nat.mul_zero,Nat.zero_add,append_nil]
  | cons x xs ih =>
    have hz := h (x::xs)
    simp only [cons_append] at hz ⊢
    rw [cuts,hz,Nat.mul_zero,Nat.zero_add,ih]
    simp

theorem hare_cut (ha : Below a m) (hb : Below b m) (ne : b ≠ []) :
    D H (a ++ [m] ++ b ++ [m]) = D H a * D H b := by
  have hz (p : Word) : H (p ++ [m] ++ (b ++ [m])) = 0 := by
    rw [← append_assoc]; exact hare_gap p hb ne
  unfold D
  rw [append_assoc (a ++ [m]), cut_at a hz]
  have aux (L u : Word) (he : b = L ++ u) (hn : L ≠ []) :
      cuts H H (a ++ [m] ++ L) (u ++ [m]) = 0 := by
    have hL := (below_append.mp (he ▸ hb : Below (L ++ u) m)).1
    induction u generalizing L with
    | nil =>
      have hh : Below L m := by simpa using hL
      rw [nil_append,cuts,bad hare a m L hn hh,cuts,hare_gap a hh hn]
      simp
    | cons x xs ih =>
      rw [cons_append,cuts,bad hare a m L hn hL,Nat.zero_mul,Nat.zero_add,append_assoc]
      apply ih (L ++ [x]) (by simp [he]) (by simp)
      exact (below_append.mp (show Below ((L ++ [x]) ++ xs) m by simpa [he] using hb)).1
  cases b with
  | nil => contradiction
  | cons x xs =>
    rw [cons_append,cuts,aux [x] xs rfl (by simp),Nat.add_zero]
    rw [← cons_append, binary hare a m ha, binary hare _ _ hb]

theorem tortoise_cut {z : Nat} (ha : Below a z) (hz : z < m) (hb : Below b m)
    (na : a ≠ []) (nb : b ≠ []) (ta : T a = 1) (tb : T b = 1) :
    D T ((z::a) ++ [m] ++ b ++ [m]) = D T a + D T b + 2 := by
  have hza : Below (z::a) m := by
    intro y hy
    rcases mem_cons.mp hy with rfl | h
    · exact hz
    · exact Nat.lt_trans (ha _ h) hz
  have hd : Dead T z a := (start_tower (rules tortoise (k:=2) (by decide)) ha 1).1
  have d1 : D T (z::a) = 1 :=
    (two_terms (rules tortoise (k:=2) (by decide)) na hd).trans ta
  have t1 : T ((z::a) ++ [m] ++ b ++ [m]) = 1 := by
    rw [tortoise_gap hza hb,d1,tb]
  let p := (z::a) ++ [m]
  have skip : cuts T T p (b ++ [m]) = D T b + 1 := by
    have hp : T p = 1 := (binary tortoise _ _ hza).trans d1
    have hq : T (b ++ [m]) = D T b := binary tortoise _ _ hb
    cases b with
    | nil => contradiction
    | cons x xs =>
      rw [cons_append,cuts,← cons_append,hp,hq,Nat.one_mul,cuts_skip]
      · rw [cuts,cuts,empty]
        have hlow : T (p ++ [x] ++ xs) = 0 := by
          rw [append_assoc]; exact bad tortoise (z::a) m (x::xs) nb hb
        rw [hlow, append_assoc p [x] xs]
        change D T (x::xs) + (0 * T [m] + T (p ++ (x::xs) ++ [m]) * 1) = _
        rw [show T (p ++ (x::xs) ++ [m]) = 1 from t1]
        simp
      · intro u v he
        rw [append_assoc]
        exact bad tortoise (z::a) m (x::u) (by simp)
          (below_append.mp (show Below ((x::u) ++ v) m by simpa [he] using hb)).1
  let tail := [m] ++ b ++ [m]
  have e1 : T ((z::a) ++ tail) = 1 := by simpa [tail] using t1
  have e2 : T (a ++ tail) = D T a := by
    simpa [tail,tb] using tortoise_gap (below_mono ha (Nat.le_of_lt hz)) hb
  have e3 : cuts T T (z::a) tail = D T b + 1 := by
    change cuts T T (z::a) (m::(b ++ [m])) = _
    rw [cuts,hd a [] (append_nil _).symm na,Nat.zero_mul,Nat.zero_add]
    exact skip
  rw [show (z::a) ++ [m] ++ b ++ [m] = (z::a) ++ tail by simp [tail]]
  unfold D
  rw [cons_append,middle (rules tortoise (k:=2) (by decide)) na hd,← cons_append,e1,e2,e3]
  unfold D
  omega

/-- Con un bloque final no vacío, los dos cortes de H quedan determinados. -/
theorem outerH (ha : Below a m) (hb : Below b m) (hc : Below c m)
    (nb : b ≠ []) (nc : c ≠ []) :
    forest H 2 (a ++ [m] ++ b ++ [m] ++ c) = D H a * D H b * H c := by
  have h₀ := rules hare (k:=2) (by decide)
  have hh : ∀ p : Word, D H (p ++ [m] ++ (b ++ [m] ++ c)) = 0 := by
    intro p
    rw [← append_assoc,← append_assoc]
    unfold D
    rw [forced h₀ _ m hc (guard_base h₀ nc hc), hare_gap p hb nb,Nat.zero_mul]
  change cuts H (D H) [] _ = _
  rw [append_assoc (a ++ [m] ++ b), append_assoc (a ++ [m])]
  rw [show b ++ ([m] ++ c) = b ++ [m] ++ c by simp, cut_at a hh]
  have aux (u v : Word) (he : b = u ++ v) (hn : u ≠ []) :
      cuts H (D H) (a ++ [m] ++ u) (v ++ [m] ++ c) = 0 := by
    have hu := (below_append.mp (he ▸ hb : Below (u ++ v) m)).1
    induction v generalizing u with
    | nil =>
      rw [nil_append,singleton_append,cuts,bad hare a m u hn hu,Nat.zero_mul,Nat.zero_add,
        late h₀ _ c m hc,hare_gap a hu hn,Nat.zero_mul]
    | cons x xs ih =>
      rw [cons_append,cons_append,cuts,bad hare a m u hn hu,Nat.zero_mul,Nat.zero_add,append_assoc]
      apply ih (u ++ [x]) (by simp [he]) (by simp)
      exact (below_append.mp (show Below ((u ++ [x]) ++ xs) m by simpa [he] using hb)).1
  have hc' : D H (b ++ [m] ++ c) = D H b * H c := by
    unfold D
    rw [forced h₀ b m hc (guard_base h₀ nc hc),binary hare _ _ hb]
  cases b with
  | nil => contradiction
  | cons x xs =>
    rw [cons_append,cons_append,cuts,aux [x] xs rfl (by simp),Nat.add_zero,
      ← cons_append,← cons_append,hc',binary hare _ _ ha,Nat.mul_assoc]

theorem outerT (ha : Below a m) (hb : Below b m) (hc : Below c m)
    (nc : c ≠ []) :
    forest T 1 (a ++ [m] ++ b ++ [m] ++ c) = D T a * T b * T c := by
  have ht := rules tortoise (k:=2) (by decide)
  change cuts T T [] _ = _
  rw [forced ht _ m hc (guard_base ht nc hc),tortoise_gap ha hb]
end
end Joint
