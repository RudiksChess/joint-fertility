import Joint.Blocks

namespace Joint
open Fertility List Mode

/-- Las dos cardinalidades se exigen para una MISMA palabra no vacía. -/
def Realizes (a b : Nat) := ∃ w : Word, w ≠ [] ∧ Uniform 2 w ∧
    Counts (fun u => run hare u = w) a ∧ Counts (fun u => run tortoise u = w) b

theorem as_function (s : Mode) (w : Word) :
    Counts (fun u => run s u = w) (score s w) := by
  apply (counts s w).congr
  intro u
  have h : Pass s u (run s u) := Classical.choose_spec (total s u)
  exact ⟨functional h,fun e => e ▸ h⟩

structure Pack (w : Word) (lo hi : Nat) : Prop where
  low : From w lo
  high : Below w hi
  bound : Bounded 2 w

variable {u v : Word} {l m n : Nat}
theorem Pack.cat (hu : Pack u l m) (hv : Pack v m n)
    (h : l ≤ m) (g : m ≤ n) : Pack (u ++ v) l n := by
  refine ⟨?_,below_append.mpr ⟨below_mono hu.high g,hv.high⟩,?_⟩
  · intro x hx
    exact (mem_append.mp hx).elim (hu.low x) (fun e => Nat.le_trans h (hv.low x e))
  · intro x
    rw [count_append]
    by_cases hx : x < m
    · rw [count_eq_zero_of_not_mem (l:=v) (fun e => Nat.not_lt_of_ge (hv.low x e) hx)]
      exact hu.bound x
    · rw [count_eq_zero_of_not_mem (l:=u) (fun e => hx (hu.high x e)),Nat.zero_add]
      exact hv.bound x

theorem Pack.mark (hu : Pack u l m) (hv : Pack v m n)
    (h : l ≤ m) (g : m ≤ n) : Pack (u ++ [n] ++ v ++ [n]) l (n+1) := by
  have huv := hu.cat hv h g
  refine ⟨?_,?_,?_⟩
  · intro x hx
    simp only [mem_append,mem_singleton] at hx
    rcases hx with ((hx | rfl) | hx) | rfl
    · exact hu.low x hx
    · omega
    · exact Nat.le_trans h (hv.low x hx)
    · omega
  · simp only [below_append]
    exact ⟨⟨⟨below_mono hu.high (by omega),by simp [Below]⟩,
      below_mono hv.high (by omega)⟩,by simp [Below]⟩
  · intro x
    by_cases e : n = x
    · subst x
      have h0 := count_eq_zero_of_not_mem (l:=u ++ v) (a:=n)
        (fun hn => Nat.lt_irrefl _ (huv.high n hn))
      rw [count_append] at h0
      simp only [count_append,count_singleton,beq_self_eq_true,↓reduceIte]
      omega
    · simpa [count_append,count_singleton,e] using huv.bound x

theorem Pack.order (h : Pack u l m) (ne : u ≠ []) : l < m := by
  obtain ⟨x,t,rfl⟩ := exists_cons_of_ne_nil ne
  exact Nat.lt_of_le_of_lt (h.low x (by simp)) (h.high x (by simp))

theorem uniform_end {c : Word} (hw : Uniform 2 (u ++ v ++ c))
    (hb : Below (u ++ v ++ c) n) :
    Uniform 2 (u ++ [n] ++ v ++ [n] ++ c ++ [n+1,n+1]) := by
  intro x
  have eq : count x (u ++ [n] ++ v ++ [n] ++ c ++ [n+1,n+1]) =
      count x (u ++ v ++ c) + count x [n,n] + count x [n+1,n+1] := by
    simp only [count_append,count_cons,count_nil]; omega
  rw [eq]
  by_cases h : n ≤ x
  · rw [count_eq_zero_of_not_mem (fun e => Nat.not_lt_of_ge h (hb x e))]
    by_cases h0 : n = x
    · subst x; simp
    · by_cases h1 : n+1 = x
      · subst x; simp
      · simp [h0,h1]
  · simpa [count_cons,show n ≠ x by omega,show n+1 ≠ x by omega] using hw x

local notation "H" => score hare
local notation "T" => score tortoise

/-- La última pieza completa las multiplicidades sin alterar el producto. -/
theorem lift_block (hu : Pack u 1 m) (hv : Pack v m n) (h : 1 ≤ m) (ne : v ≠ []) :
    Realizes (D H u * D H v) (D T u * T v) := by
  have g := hv.order ne
  have hpack := hu.cat hv h (by omega)
  obtain ⟨c,f,hc,hl,he⟩ := filler hpack.high (by omega)
    (fun hz => Nat.not_succ_le_zero _ (hpack.low _ hz)) hpack.bound
  have hu' := below_mono hu.high (Nat.le_of_lt g)
  let q := u ++ [n] ++ v ++ [n] ++ c
  have hq : Below q (n+1) := below_append.mpr
    ⟨(hu.mark hv h (by omega)).high,below_mono hl (by omega)⟩
  refine ⟨q ++ [n+1,n+1],by simp,
    uniform_end he (below_append.mpr ⟨hpack.high,hl⟩),?_,?_⟩
  · have e : H (q ++ [n+1,n+1]) = D H u * D H v := by
      calc
        _ = forest H 2 q := hare_root 2 hq
        _ = D H u * D H v := by
          unfold q
          rw [outerH hu' hv.high hl ne hc.ne,hc.one,Nat.mul_one]
    exact e ▸ as_function hare _
  · have e : T (q ++ [n+1,n+1]) = D T u * T v := by
      calc
        _ = forest T 1 q := tortoise_root 1 hq
        _ = D T u * T v := by
          unfold q
          rw [outerT hu' hv.high hl hc.ne, hc.one, Nat.mul_one]
    exact e ▸ as_function tortoise _

/-- A determina el segundo conteo, mientras B multiplica el primero por p. -/
theorem finish {a b p : Nat} (hu : Pack u 1 m) (hv : Pack v m n)
    (h : 1 ≤ m) (h1 : D H u = a) (h2 : D T u = b) (ht : Tight v p) :
    Realizes (a*p) b := by
  have e := lift_block hu hv h ht.ne
  rwa [h1,h2,ht.two,ht.one,Nat.mul_one] at e

theorem composite_row (r p b : Nat) (hr : 2 ≤ r) (hp : 2 ≤ p) (hb : r+4 ≤ b) :
    Realizes (r*p) b := by
  obtain ⟨R,z,tR,ur,lr,cr⟩ := block (f:=b-r-2) 1 (by omega)
  obtain ⟨X,x,tX,ux,lx,cx⟩ := block (f:=r) (z+1) hr
  obtain ⟨B,y,tB,ub,lb,cb⟩ := block (f:=p) (x+1) hp
  have hR : Pack R 1 z := ⟨lr,ur,cr⟩
  have hX : Pack X (z+1) x := ⟨lx,ux,cx⟩
  have hz := hR.order tR.ne
  have hzx := hX.order tX.ne
  have hZ : Pack (z::R) 1 (z+1) := by
    refine ⟨?_,?_,(add_fresh cr (by decide) (fun e => Nat.lt_irrefl _ (ur z e))).1⟩
    · intro u h
      rcases mem_cons.mp h with rfl | h
      · omega
      · exact lr _ h
    · intro u h
      rcases mem_cons.mp h with rfl | h
      · omega
      · have := ur u h; omega
  apply finish (hZ.mark hX (by omega) (by omega)) (v:=B) (n:=y)
    ⟨lb,ub,cb⟩ (by omega) _ _ tB
  · rw [hare_cut (below_mono hZ.high (by omega)) ux tX.ne,tX.two]
    have hd : Dead H z R := (start_tower (rules hare (k:=2) (by decide)) ur 1).1
    unfold D
    rw [two_terms (rules hare (k:=2) (by decide)) tR.ne hd,tR.one,Nat.one_mul]
  · rw [tortoise_cut ur (by omega) ux tR.ne tX.ne (tR.one _) (tX.one _),tR.two,tX.two]
    omega

theorem low_row (p : Nat) (hp : 2 ≤ p) : Realizes (2*p) 4 := by
  obtain ⟨v,n,hv,ub,lb,cb⟩ := block (f:=p) 3 hp
  have ha : Pack [2,1,2] 1 3 := by
    refine ⟨by simp [From],by simp [Below],?_⟩
    intro x
    by_cases h : 2 = x
    · subst x; decide
    · simp [count_cons,h]; split <;> omega
  apply finish ha (v:=v) (n:=n) ⟨lb,ub,cb⟩ (by decide) _ _ hv
  · have e := hare_cut (a:=[]) (b:=[1]) (m:=2) (by simp [Below]) (by simp [Below]) (by simp)
    simpa [D,cuts,empty,(single 1).one] using e
  · have h : T [2,1,2] = 1 := by
      have e := tortoise_gap (a:=[]) (b:=[1]) (m:=2) (by simp [Below]) (by simp [Below])
      simpa [D,cuts,empty,(single 1).one] using e
    have h' : T [1,2] = 2 := (binary tortoise [1] 2 (by simp [Below])).trans ((single 1).two _)
    have h0 : T [2,1] = 0 := bad tortoise [] 2 [1] (by simp) (by simp [Below])
    simp [D,cuts,empty,h,h',h0,(single 2).one]

/-- Todas las parejas positivas multiplicadas por cuatro. -/
theorem scaled (a b : Nat) (ha : 0 < a) (hb : 0 < b) : Realizes (4*a) (4*b) := by
  rw [show 4*a = 2*(2*a) by omega]
  by_cases e : b = 1
  · subst b; exact low_row _ (by omega)
  · exact composite_row _ _ _ (by decide) (by omega) (by omega)

theorem rational_ratio (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    ∃ x y, 0 < x ∧ 0 < y ∧ Realizes x y ∧ x*b = y*a := by
  refine ⟨4*a,4*b,by omega,by omega,scaled a b ha hb,?_⟩
  rw [Nat.mul_assoc, Nat.mul_comm a b, ← Nat.mul_assoc]

theorem composite_diagonal (r p : Nat) (hr : 2 ≤ r) (hp : 2 ≤ p) :
    Realizes (r*p) (r*p) := by
  by_cases e : 3 ≤ p
  · have := Nat.mul_le_mul_left r e
    apply composite_row r p _ hr hp
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_one] at this
    omega
  · have h : p = 2 := by omega
    subst p
    by_cases g : r = 2
    · subst r; exact low_row 2 (by decide)
    · rw [Nat.mul_comm]
      exact composite_row _ _ _ (by decide) hr (by omega)
end Joint
