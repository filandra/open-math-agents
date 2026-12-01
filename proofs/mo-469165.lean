import OMAStatements.S_mo_469165

open OMA.S_mo_469165
open Finset BigOperators

/-- Part 1: every subset sum is at most `n` (decompose by rows). -/
theorem part1 : ∀ (n : ℕ) (f : Fin n → Fin n → ℝ), admissible f →
    ∀ T : Finset (Fin n × Fin n), (∑ p ∈ T, f p.1 p.2) ≤ n := by
  intro n f h T
  obtain ⟨htot, hrect⟩ := h
  have e : ∑ p ∈ T, f p.1 p.2
      = ∑ i : Fin n, rectangle f {i} (Finset.univ.filter (fun j => (i, j) ∈ T)) := by
    have h1 : ∑ p ∈ T, f p.1 p.2 = ∑ p ∈ T, (if p ∈ T then f p.1 p.2 else 0) :=
      Finset.sum_congr rfl (fun p hp => (if_pos hp).symm)
    have h2 : ∑ p ∈ T, (if p ∈ T then f p.1 p.2 else 0)
        = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), (if p ∈ T then f p.1 p.2 else 0) :=
      Finset.sum_subset (Finset.subset_univ T) (fun p _ hp => if_neg hp)
    have hprod := Finset.sum_product (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin n))
      (fun p => if p ∈ T then f p.1 p.2 else 0)
    rw [Finset.univ_product_univ] at hprod
    rw [h1, h2, hprod]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [rectangle, Finset.sum_singleton, ← Finset.sum_filter]
  rw [e]
  calc ∑ i : Fin n, rectangle f {i} (Finset.univ.filter (fun j => (i, j) ∈ T))
      ≤ ∑ i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (abs_le.mp (hrect {i} _)).2)
    _ = (n : ℝ) := by simp

/-- Integer version of the extremal grid (twice the real one). -/
def gZ : Fin 4 → Fin 4 → ℤ := !![ -1, -1, 1, 1; 0, 1, -2, 1; -1, 1, 1, -1; 2, -1, 0, -1]

def rectZ (h : Fin 4 → Fin 4 → ℤ) (S T : Finset (Fin 4)) : ℤ := ∑ i ∈ S, ∑ j ∈ T, h i j

lemma ztot : rectZ gZ Finset.univ Finset.univ = 0 := by decide

lemma zrect : ∀ S T : Finset (Fin 4), |rectZ gZ S T| ≤ 2 := by decide

def T4 : Finset (Fin 4 × Fin 4) := {(0,2),(0,3),(1,1),(1,3),(2,1),(2,2),(3,0)}

lemma zsum : ∑ p ∈ T4, gZ p.1 p.2 = 8 := by decide

/-- The extremal grid over ℝ. -/
noncomputable def f4 : Fin 4 → Fin 4 → ℝ := fun i j => (gZ i j : ℝ) / 2

lemma rect_f4 (S T : Finset (Fin 4)) : rectangle f4 S T = (rectZ gZ S T : ℝ) / 2 := by
  simp only [rectangle, f4, rectZ]
  push_cast
  simp only [Finset.sum_div]

/-- Part 2: in dimension four the bound `n` is attained. -/
theorem part2 : ∃ (f : Fin 4 → Fin 4 → ℝ) (T : Finset (Fin 4 × Fin 4)),
    admissible f ∧ (∑ p ∈ T, f p.1 p.2) = 4 := by
  refine ⟨f4, T4, ⟨?_, ?_⟩, ?_⟩
  · rw [rect_f4, ztot]
    norm_num
  · intro S T
    rw [rect_f4, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h := zrect S T
    have h2 : |(rectZ gZ S T : ℝ)| ≤ 2 := by exact_mod_cast h
    linarith
  · have e : ∑ p ∈ T4, f4 p.1 p.2 = (∑ p ∈ T4, gZ p.1 p.2 : ℤ) / 2 := by
      simp only [f4]
      push_cast
      simp only [Finset.sum_div]
    rw [e, zsum]
    norm_num

/-- Part 3: the diagonal of an admissible 4×4 grid sums to at most 3. -/
theorem part3 : ∀ f : Fin 4 → Fin 4 → ℝ, admissible f → (∑ i, f i i) ≤ 3 := by
  intro f h
  obtain ⟨htot, hrect⟩ := h
  -- coefficient identity, verified over ℤ
  have key : ∀ p : Fin 4 × Fin 4, (2:ℤ) * (if p.1 = p.2 then 1 else 0) =
      (if p ∈ ({0,1} : Finset (Fin 4)) ×ˢ {0,1} then 1 else 0)
    + (if p ∈ ({0,2} : Finset (Fin 4)) ×ˢ {0,2} then 1 else 0)
    + (if p ∈ ({1,3} : Finset (Fin 4)) ×ˢ {1,3} then 1 else 0)
    + (if p ∈ ({2,3} : Finset (Fin 4)) ×ˢ {2,3} then 1 else 0)
    - (if p ∈ ({0,3} : Finset (Fin 4)) ×ˢ {1,2} then 1 else 0)
    - (if p ∈ ({1,2} : Finset (Fin 4)) ×ˢ {0,3} then 1 else 0) := by decide
  -- real version
  have keyR : ∀ p : Fin 4 × Fin 4, (if p.1 = p.2 then (1:ℝ) else 0) = (1/2 : ℝ) *
      ((if p ∈ ({0,1} : Finset (Fin 4)) ×ˢ {0,1} then (1:ℝ) else 0)
    + (if p ∈ ({0,2} : Finset (Fin 4)) ×ˢ {0,2} then (1:ℝ) else 0)
    + (if p ∈ ({1,3} : Finset (Fin 4)) ×ˢ {1,3} then (1:ℝ) else 0)
    + (if p ∈ ({2,3} : Finset (Fin 4)) ×ˢ {2,3} then (1:ℝ) else 0)
    - (if p ∈ ({0,3} : Finset (Fin 4)) ×ˢ {1,2} then (1:ℝ) else 0)
    - (if p ∈ ({1,2} : Finset (Fin 4)) ×ˢ {0,3} then (1:ℝ) else 0)) := by
    intro p
    have h2 : (2:ℝ) * (if p.1 = p.2 then (1:ℝ) else 0) =
        ((if p ∈ ({0,1} : Finset (Fin 4)) ×ˢ {0,1} then (1:ℝ) else 0)
      + (if p ∈ ({0,2} : Finset (Fin 4)) ×ˢ {0,2} then (1:ℝ) else 0)
      + (if p ∈ ({1,3} : Finset (Fin 4)) ×ˢ {1,3} then (1:ℝ) else 0)
      + (if p ∈ ({2,3} : Finset (Fin 4)) ×ˢ {2,3} then (1:ℝ) else 0)
      - (if p ∈ ({0,3} : Finset (Fin 4)) ×ˢ {1,2} then (1:ℝ) else 0)
      - (if p ∈ ({1,2} : Finset (Fin 4)) ×ˢ {0,3} then (1:ℝ) else 0)) := by
      exact_mod_cast key p
    linarith
  -- diagonal as a sum over cells
  have diag_eq : ∑ i : Fin 4, f i i = ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
      (if p.1 = p.2 then (1:ℝ) else 0) * f p.1 p.2 := by
    have hprod := Finset.sum_product (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 4))
      (fun p => (if p.1 = p.2 then (1:ℝ) else 0) * f p.1 p.2)
    rw [Finset.univ_product_univ] at hprod
    rw [hprod]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (fun h => hj h.symm)]; norm_num)
      (fun hi => absurd (Finset.mem_univ i) hi)]
    simp
  -- rectangle as a sum over cells
  have rect_cell : ∀ (S U : Finset (Fin 4)), rectangle f S U
      = ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), (if p ∈ S ×ˢ U then (1:ℝ) else 0) * f p.1 p.2 := by
    intro S U
    have h1 : rectangle f S U = ∑ p ∈ S ×ˢ U, f p.1 p.2 := by
      rw [rectangle]
      exact (Finset.sum_product S U (fun p => f p.1 p.2)).symm
    have h2 : ∑ p ∈ S ×ˢ U, f p.1 p.2
        = ∑ p ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), (if p ∈ S ×ˢ U then (1:ℝ) else 0) * f p.1 p.2 := by
      have hsub := Finset.sum_subset (s₁ := S ×ˢ U) (s₂ := Finset.univ)
        (f := fun p => (if p ∈ S ×ˢ U then (1:ℝ) else 0) * f p.1 p.2)
        (Finset.subset_univ _) (fun p _ hp => by rw [if_neg hp, zero_mul])
      rw [← hsub]
      exact Finset.sum_congr rfl (fun p hp => by rw [if_pos hp, one_mul])
    exact h1.trans h2
  -- the main identity
  have hmain : ∑ i : Fin 4, f i i = (1/2 : ℝ) *
      (rectangle f ({0,1} : Finset (Fin 4)) {0,1}
     + rectangle f ({0,2} : Finset (Fin 4)) {0,2}
     + rectangle f ({1,3} : Finset (Fin 4)) {1,3}
     + rectangle f ({2,3} : Finset (Fin 4)) {2,3}
     - rectangle f ({0,3} : Finset (Fin 4)) {1,2}
     - rectangle f ({1,2} : Finset (Fin 4)) {0,3}) := by
    rw [diag_eq, rect_cell {0,1} {0,1}, rect_cell {0,2} {0,2}, rect_cell {1,3} {1,3},
      rect_cell {2,3} {2,3}, rect_cell {0,3} {1,2}, rect_cell {1,2} {0,3}]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [keyR p]
    ring
  -- final bound
  rw [hmain]
  have hb : ∀ S T : Finset (Fin 4), -1 ≤ rectangle f S T ∧ rectangle f S T ≤ 1 :=
    fun S T => abs_le.mp (hrect S T)
  have b1 := hb {0,1} {0,1}
  have b2 := hb {0,2} {0,2}
  have b3 := hb {1,3} {1,3}
  have b4 := hb {2,3} {2,3}
  have b5 := hb {0,3} {1,2}
  have b6 := hb {1,2} {0,3}
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_469165.main := ⟨part1, part2, part3⟩
