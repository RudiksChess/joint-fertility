import Joint.Optimal

/-! El bloque entre las dos copias del segundo máximo en la diagonal prima. -/
namespace Joint
open Fertility Mode List
local notation "H" => score hare
local notation "T" => score tortoise
variable {u v c : Word} {m n p : Nat}

theorem realize_middle (hv : Pack v 1 n) (ne : v ≠ []) :
    Realizes (D H v) (T v) := by
  have hu : Pack [] 1 1 := ⟨by simp [From],by simp [Below],by simp [Bounded]⟩
  have h := lift_block hu hv (by decide) ne
  have e (s : Mode) : D (score s) [] = 1 := by simp [D,cuts,empty]
  rwa [e,e,Nat.one_mul,Nat.one_mul] at h

private theorem balance_unit (bd : Bounded 2 u) (h : H u = 1) : bal u ≤ 0 :=
  (hare_small u bd (by omega) (by omega)).2 h

private theorem unit_cut (bd : Bounded 2 u) (l : Below u m) (h : D H u = 1) :
    bal (u ++ [m]) ≤ 0 := by
  refine balance_unit ?_ ((binary hare _ _ l).trans h)
  intro x
  rw [count_append]
  by_cases hx : x = m
  · subst x
    rw [count_eq_zero_of_not_mem (show m ∉ u from fun hm => Nat.lt_irrefl _ (l m hm))]
    simp
  · rw [count_eq_zero_of_not_mem (show x ∉ [m] by simp [hx]),Nat.add_zero]
    exact bd x

private theorem middle_nonunit (bd : Bounded 2 v) (l : Below v m) (ne : v ≠ [])
    (pt : 0 < T v) : D H v ≠ 1 := by
  intro h
  have e := unit_cut bd l h
  rw [bal_last l ne] at e
  obtain ⟨_,pv⟩ := positive.mp pt
  have := (tortoise_bal pv).1
  omega

/-- The irreducibility hypothesis is the elementary factor test for a prime.
The other hypotheses describe the two products in the outer cut lemma. -/
theorem prime_middle (hp : 2 ≤ p) (prime : ∀ a b : Nat, a*b = p → a = 1 ∨ b = 1)
    (bu : Bounded 2 u) (bv : Bounded 2 v) (bc : Bounded 2 c)
    (lu : Below u m) (lv : Below v m) (ne : v ≠ [])
    (hh : D H u * D H v * H c = p) (ht : D T u * T v * T c = p) :
    D H v = p ∧ T v = p := by
  have hpos : 0 < D T u * T v * T c := by omega
  have muv := Nat.pos_of_mul_pos_right hpos
  have pt : 0 < T v := Nat.pos_of_mul_pos_left muv
  have he : D H v * (D H u * H c) = p := by
    rw [← Nat.mul_assoc,Nat.mul_comm (D H v)]; exact hh
  have both := (prime _ _ he).resolve_left (middle_nonunit bv lv ne pt)
  obtain ⟨au,ac⟩ : D H u = 1 ∧ H c = 1 := by
    have pos : 0 < D H u * H c := by omega
    have aa : 0 < D H u := Nat.pos_of_mul_pos_right pos
    have bb : 0 < H c := Nat.pos_of_mul_pos_left pos
    have a := Nat.mul_le_mul_right (H c) aa
    have b := Nat.mul_le_mul_left (D H u) bb
    rw [Nat.one_mul] at a
    rw [Nat.mul_one] at b
    omega
  have tu := tortoise_le_one (unit_cut bu lu au)
  rw [binary tortoise _ _ lu] at tu
  change D T u ≤ 1 at tu
  have tc := tortoise_le_one (balance_unit bc ac)
  have pu : 0 < D T u := Nat.pos_of_mul_pos_right muv
  have pc : 0 < T c := Nat.pos_of_mul_pos_left hpos
  rw [show D T u = 1 by omega,show T c = 1 by omega,Nat.one_mul,Nat.mul_one] at ht
  rw [both,Nat.mul_one] at he
  exact ⟨he,ht⟩
end Joint
