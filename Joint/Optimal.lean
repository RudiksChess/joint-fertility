import Joint
import Joint.Hare

namespace Joint
open Fertility Mode

theorem small_hare {a b : Nat} (p : Realizes a b) (ha : 0 < a) (sa : a ≤ 3) : b ≤ 1 := by
  obtain ⟨w,_,hu,h,t⟩ := p
  have eh := h.unique (as_function hare w)
  have et := t.unique (as_function tortoise w)
  rw [et]
  exact tortoise_le_one (hare_uniform hu (eh ▸ ha) (eh ▸ sa))

def Universal (c : Nat) :=
  0 < c ∧ ∀ a b : Nat, 0 < a → 0 < b → Realizes (c*a) (c*b)

/-- El par (c, 2c) descarta las tres escalas positivas menores. -/
theorem least_scale : Universal 4 ∧ ∀ c, Universal c → 4 ≤ c := by
  refine ⟨⟨by decide,scaled⟩,?_⟩
  rintro c ⟨hc,h⟩
  have p := h 1 2 (by decide) (by decide)
  rw [Nat.mul_one] at p
  by_cases h' : c ≤ 3
  · have := small_hare p hc h'
    omega
  omega
end Joint
