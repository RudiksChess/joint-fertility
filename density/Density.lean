import Joint
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Densidad en los cuadrados positivos. El conjunto de excepciones está
contenido en las filas primas, la fila uno y una franja de altura √n+3. -/
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Joint

def square (n : ℕ) := Icc 1 n ×ˢ Icc 1 n
def attained (n : ℕ) := (square n).filter fun p => Realizes p.1 p.2
def missed (n : ℕ) := (square n).filter fun p => ¬Realizes p.1 p.2

theorem interior {x y n : ℕ} (hx : 2 ≤ x) (h : ¬x.Prime)
    (hn : x ≤ n) (hy : n.sqrt + 4 ≤ y) : Realizes x y := by
  have hr := (Nat.minFac_prime (show x ≠ 1 by omega)).two_le
  have hlt := (Nat.not_prime_iff_minFac_lt hx).mp h
  have hl : x.minFac ≤ n.sqrt := Nat.le_sqrt.mpr (by
    rw [← sq]; exact (Nat.minFac_sq_le_self (by omega) h).trans hn)
  obtain ⟨p,hp⟩ := Nat.minFac_dvd x
  have hp2 : 2 ≤ p := by
    by_contra! h'
    have := Nat.mul_le_mul_left x.minFac (show p ≤ 1 by omega)
    rw [mul_one] at this
    omega
  exact hp.symm ▸ composite_row x.minFac p y hr hp2 (by omega)

theorem missing_bound (n : ℕ) :
    #(missed n) ≤ (n.primeCounting + n.sqrt + 4) * n := by
  let A := insert 1 (n+1).primesBelow
  let B := Icc 1 n
  let E := Icc 1 (n.sqrt+3)
  have sub : missed n ⊆ (A ×ˢ B) ∪ (B ×ˢ E) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hxy,hmiss⟩ := mem_filter.mp hp
    obtain ⟨hxb,hyb⟩ := mem_product.mp hxy
    obtain ⟨hx,hxn⟩ := mem_Icc.mp hxb
    obtain ⟨hy,_⟩ := mem_Icc.mp hyb
    by_cases low : y ≤ n.sqrt+3
    · exact mem_union.mpr (.inr (mem_product.mpr ⟨hxb,mem_Icc.mpr ⟨hy,low⟩⟩))
    apply mem_union.mpr; left
    refine mem_product.mpr ⟨mem_insert.mpr ?_,hyb⟩
    by_cases one : x = 1
    · exact .inl one
    right
    refine Nat.mem_primesBelow.mpr ⟨by omega,?_⟩
    by_contra hp
    exact hmiss (interior (by omega) hp hxn (by omega))
  have ha : #A ≤ n.primeCounting + 1 := by
    have ha := card_insert_le 1 (n+1).primesBelow
    rw [Nat.primesBelow_card_eq_primeCounting'] at ha
    exact ha
  have hb : #B = n := by simp [B]
  have he : #E = n.sqrt+3 := by simp [E]
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  rw [card_product,card_product,hb,he]
  calc
    _ ≤ (n.primeCounting + 1)*n + n*(n.sqrt+3) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ ha) _
    _ = _ := by ring

private theorem sparse_primes :
    Tendsto (fun n : ℕ => (n.primeCounting : ℝ) / n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht := (Real.tendsto_log_atTop.comp hn).const_div_atTop (Real.log 4 + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [hn.eventually (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num)),
    eventually_gt_atTop 0] with n h hn'
  rw [Nat.floor_natCast] at h
  change _ ≤ (Real.log 4 + 1) / Real.log (n : ℝ)
  apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
  rwa [div_mul_eq_mul_div]

private theorem sparse_sqrt :
    Tendsto (fun n : ℕ => (n.sqrt : ℝ) / n) atTop (𝓝 0) := by
  have hs : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (k*k)] with n hn
    exact Nat.le_sqrt.mpr hn
  have ht := (tendsto_natCast_atTop_atTop.comp hs).const_div_atTop (1:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with n hf hn
  change 0 < n.sqrt at hf
  change _ ≤ 1 / (n.sqrt : ℝ)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast Nat.sqrt_le n

theorem missing_density :
    Tendsto (fun n : ℕ => (#(missed n) : ℝ) / (n:ℝ)^2) atTop (𝓝 0) := by
  have h := (sparse_primes.add sparse_sqrt).add
    (tendsto_natCast_atTop_atTop.const_div_atTop (4:ℝ))
  simp only [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hb : (#(missed n) : ℝ) ≤ (n.primeCounting + (n.sqrt:ℝ) + 4) * n := by
    exact_mod_cast missing_bound n
  apply (div_le_div_of_nonneg_right hb (sq_nonneg _)).trans
  field_simp
  exact le_of_eq (by ring)

/-- The numerator counts actual same-target pairs, each exactly once. -/
theorem density_one :
    Tendsto (fun n : ℕ => (#(attained n) : ℝ) / (n:ℝ)^2) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub missing_density
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : #(attained n) + #(missed n) = n^2 := by
    unfold attained missed
    rw [card_filter_add_card_filter_not]
    simp [square,sq]
  have hr : (#(attained n):ℝ) + (#(missed n):ℝ) = (n:ℝ)^2 := by exact_mod_cast he
  field_simp
  linarith
end Joint
