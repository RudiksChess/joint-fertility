import Joint.Cuts

/-! Bloques con una preimagen bajo cada mapa. La letra 0 se reserva
para el caso en que la lista de letras pendientes tiene longitud par. -/
namespace Joint
open Fertility List Mode
variable {w : Word} {a b f : Nat}

structure Tight (w : Word) (f : Nat) : Prop where
  ne : w ≠ []
  one : ∀ s, score s w = 1
  two : ∀ s, D (score s) w = f

theorem single (x : Nat) : Tight [x] 2 := by
  refine ⟨by simp, fun s => one_score (rules s (k:=2) (by decide)) x, fun s => ?_⟩
  have h := one_score (rules s (k:=2) (by decide)) x
  simp [D,cuts,h,empty]

theorem double (x : Nat) : Tight [x,x] 3 := by
  have two (s : Mode) : score s [x,x] = 1 := (rules s (k:=2) (by decide)).pure x 2
  refine ⟨by simp,two,fun s => ?_⟩
  simp [D,cuts,two,empty,(single x).one]

theorem grow (h : Tight w f) (ha : Below w a) (hab : a < b) :
    Tight ((a::w) ++ [b]) (f+2) := by
  have hb : Below (a::w) b := by
    intro x hx
    rcases mem_cons.mp hx with rfl | hx
    · exact hab
    · exact Nat.lt_trans (ha x hx) hab
  have both (s : Mode) := plus_two (rules s (k:=2) (by decide))
    (binary s) h.ne (show Dead (score s) a w from
      (start_tower (rules s (k:=2) (by decide)) ha 1).1) hb (h.one s)
  exact ⟨by simp,fun s => (both s).1,fun s =>
    (both s).2.trans (congrArg (· + 2) (h.two s))⟩

def From (w : Word) (a : Nat) := ∀ x ∈ w, a ≤ x

theorem block {f : Nat} (lo : Nat) (hf : 2 ≤ f) :
    ∃ (w : Word) (hi : Nat), Tight w f ∧ Below w hi ∧ From w lo ∧ Bounded 2 w := by
  match f with
  | 0 | 1 => omega
  | 2 => exact ⟨[lo],lo+1,single lo,by simp [Below],by simp [From],
      fun x => Nat.le_trans count_le_length (by simp)⟩
  | 3 => exact ⟨[lo,lo],lo+1,double lo,by simp [Below],by simp [From],
      fun x => count_le_length⟩
  | n+4 =>
    obtain ⟨u,z,h,hu,hl,hc⟩ := block (f:=n+2) lo (by omega)
    have hz : lo ≤ z := by
      obtain ⟨x,l,e⟩ := exists_cons_of_ne_nil h.ne
      have hx : x ∈ u := by simp [e]
      exact Nat.le_trans (hl x hx) (Nat.le_of_lt (hu x hx))
    have hz' : Below (z::u) (z+1) := by
      intro x hx
      rcases mem_cons.mp hx with rfl | hx
      · omega
      · have := hu x hx; omega
    refine ⟨(z::u) ++ [z+1],z+2,grow h hu (Nat.lt_succ_self _),
      below_append.mpr ⟨below_mono hz' (by omega),by simp [Below]⟩,?_,?_⟩
    · intro x hx
      simp at hx
      rcases hx with rfl | hx | rfl
      · exact hz
      · exact hl x hx
      · omega
    · have hu' := (add_fresh (x:=z) hc (by decide) (fun e => Nat.lt_irrefl _ (hu z e))).1
      exact (add_fresh hu' (by decide) (fun e => Nat.lt_irrefl _ (hz' _ e))).2
termination_by f

/-- Enumerar en orden decreciente las letras que aparecen una sola vez. -/
theorem missing_list (w : Word) (n : Nat) :
    ∃ l : Word, Below l n ∧ l.Pairwise (· > ·) ∧
      ∀ x, count x l = if x < n ∧ count x w = 1 then 1 else 0 := by
  induction n with
  | zero => exact ⟨[],by simp [Below],by simp,by simp⟩
  | succ n ih =>
    obtain ⟨l,hl,hp,he⟩ := ih
    by_cases e : count n w = 1
    · refine ⟨n::l,?_,pairwise_cons.mpr ⟨hl,hp⟩,?_⟩
      · intro x hx
        rcases mem_cons.mp hx with rfl | hx
        · omega
        · have := hl x hx; omega
      · intro x
        by_cases h : n = x
        · subst x; simp [he,e]
        · rw [count_cons_of_ne h, he]
          simp [show x < n+1 ↔ x < n by omega]
    · refine ⟨l,below_mono hl (by omega),hp,fun x => ?_⟩
      by_cases h : n = x
      · subst x; simp [he,e]
      · rw [he]; simp [show x < n+1 ↔ x < n by omega]

theorem arrange (l : Word) (hp : l.Pairwise (· > ·)) (hl : From l 1) :
    ∃ (c : Word) (f : Nat), Tight c f ∧ (count 0 c = 0 ∨ count 0 c = 2) ∧
      (∀ x, 0 < x → count x c = count x l) := by
  match l with
  | [] => exact ⟨[0,0],3,double 0,by simp,fun x hx => by simp [show 0 ≠ x by omega]⟩
  | [y] =>
    have hy := hl y (by simp)
    exact ⟨[y],2,single y,Or.inl (by simp [show y ≠ 0 by omega]),by simp⟩
  | y::x::t =>
    obtain ⟨hy,hp⟩ := pairwise_cons.mp hp
    obtain ⟨hx,ht⟩ := pairwise_cons.mp hp
    obtain ⟨c,f,hc,hz,he⟩ := arrange t ht (fun a h => hl a (by simp [h]))
    have hx0 := hl x (by simp)
    have hy0 := hl y (by simp)
    have hb : Below c x := by
      intro z h
      by_cases e : z = 0
      · omega
      · apply hx
        rw [← count_pos_iff, ← he z (by omega)]
        exact count_pos_iff.mpr h
    refine ⟨(x::c) ++ [y],f+2,grow hc hb (hy x (by simp)),?_,?_⟩
    · simpa [count_append,count_cons,show x ≠ 0 by omega,show y ≠ 0 by omega] using hz
    · intro z h
      simp only [count_append,count_nil,Nat.zero_add,count_cons,he z h]
termination_by l.length

theorem filler (hb : Below w b) (hb0 : 0 < b) (h0 : 0 ∉ w) (hc : Bounded 2 w) :
    ∃ (c : Word) (f : Nat), Tight c f ∧ Below c b ∧ Uniform 2 (w ++ c) := by
  obtain ⟨l,hl,hp,he⟩ := missing_list w b
  have hzero := count_eq_zero_of_not_mem h0
  have hlo : From l 1 := by
    intro x hx
    have := count_pos_iff.mpr hx
    rw [he] at this
    by_cases e : x = 0
    · subst x; simp [hzero] at this
    · omega
  obtain ⟨c,f,ht,hz,hx⟩ := arrange l hp hlo
  refine ⟨c,f,ht,?_,?_⟩
  · intro x h
    by_cases e : x = 0
    · omega
    · apply hl
      rw [← count_pos_iff,← hx x (by omega)]
      exact count_pos_iff.mpr h
  · intro x
    rw [count_append]
    by_cases e : x = 0
    · subst x; simpa [hzero] using hz
    · rw [hx x (by omega),he]
      have := hc x
      have hpos : 0 < count x w → x < b := fun h => hb x (count_pos_iff.mp h)
      split <;> omega
end Joint
