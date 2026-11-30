import OMAStatements.S_mo_489438

open Matrix Complex Finset
open scoped Matrix

set_option maxHeartbeats 800000 in

theorem OMA.solution : type_of% @OMA.S_mo_489438.main := by
  intro n T hT i
  set hH := Matrix.isHermitian_conjTranspose_mul_self T with hHdef
  have hμn : ∀ j, 0 ≤ hH.eigenvalues j := fun j => Matrix.eigenvalues_conjTranspose_mul_self_nonneg T j
  have hdetT : T.det = ∏ j, T j j := Matrix.det_of_isUpperTriangular hT
  have hnsqhom : ∀ (s : Finset (Fin n)) (f : Fin n → ℂ),
      Complex.normSq (∏ j ∈ s, f j) = ∏ j ∈ s, Complex.normSq (f j) := by
    intro s f
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Complex.normSq_mul, ih, Finset.prod_insert ha]
  have hnormprod : Complex.normSq (T.det) = ∏ j, Complex.normSq (T j j) := by
    rw [hdetT]; exact hnsqhom _ _
  have hdetH : (Tᴴ * T).det = (Complex.normSq (T.det) : ℂ) := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose]
    simp only [Complex.star_def]
    rw [mul_comm]; exact Complex.mul_conj _
  have hprod : ∏ j, hH.eigenvalues j = ∏ j, Complex.normSq (T j j) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod _ _, Complex.ofReal_prod _ _,
      ← show ((Tᴴ * T).det : ℂ) = ∏ j, ((hH.eigenvalues j : ℝ) : ℂ) from hH.det_eq_prod_eigenvalues,
      hdetH, hnormprod, Complex.ofReal_prod _ _]
  have htrace : (Tᴴ * T).trace = ∑ i, ∑ k, (Complex.normSq (T k i) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]; exact Complex.mul_conj _
  have hsum : ∑ j, hH.eigenvalues j = ∑ j, ∑ k, Complex.normSq (T k j) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum _ _, Complex.ofReal_sum _ _,
      ← show ((Tᴴ * T).trace : ℂ) = ∑ j, ((hH.eigenvalues j : ℝ) : ℂ) from hH.trace_eq_sum_eigenvalues,
      htrace]
    exact Finset.sum_congr rfl fun j _ => (Complex.ofReal_sum _ _).symm
  refine Real.sqrt_le_sqrt ?_
  by_cases hn0 : n = 0
  · subst hn0; exact i.elim0
  by_cases hn1 : n = 1
  · subst hn1
    have hi : i = 0 := Fin.eq_zero i
    have hP1 : ∏ j : Fin 1, hH.eigenvalues j = hH.eigenvalues i := by
      rw [Fin.prod_univ_one, hi]
    have e0 : (1 - 1 : ℕ) = 0 := rfl
    rw [← hprod, hP1, e0, Nat.cast_zero, div_zero, pow_zero, div_one] <;> exact le_refl _
  have h2n : 2 ≤ n := by omega
  have hcard : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hcpos : (0:ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSnn : 0 ≤ ∑ j, ∑ k, Complex.normSq (T k j) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  have hdenn : 0 ≤ ((∑ j, ∑ k, Complex.normSq (T k j)) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) :=
    pow_nonneg (div_nonneg hSnn hcpos.le) _
  by_cases hden : 0 < ((∑ j, ∑ k, Complex.normSq (T k j)) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1)
  · rw [div_le_iff₀ hden, ← hprod,
      ← Finset.mul_prod_erase Finset.univ (fun j => hH.eigenvalues j) (Finset.mem_univ i)]
    refine mul_le_mul_of_nonneg_left ?_ (hμn i)
    have hsum1 : ∑ j ∈ Finset.univ.erase i, (1:ℝ) = ((Finset.univ.erase i).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcp : (0:ℝ) < ((Finset.univ.erase i).card : ℝ) := by rw [hcard]; exact hcpos
    have h1 := Real.geom_mean_le_arith_mean (Finset.univ.erase i) (fun _ => (1:ℝ))
      (fun j => hH.eigenvalues j) (fun j _ => zero_le_one) (by rw [hsum1]; exact hcp)
      (fun j _ => hμn j)
    rw [hsum1] at h1
    have h2 : (∏ j ∈ Finset.univ.erase i, hH.eigenvalues j) ^ (((Finset.univ.erase i).card : ℝ))⁻¹ ≤
        (∑ j ∈ Finset.univ.erase i, hH.eigenvalues j) / ((Finset.univ.erase i).card : ℝ) := by
      simpa using h1
    have hX : 0 ≤ ∏ j ∈ Finset.univ.erase i, hH.eigenvalues j :=
      Finset.prod_nonneg fun j _ => hμn j
    have e1 : ((∏ j ∈ Finset.univ.erase i, hH.eigenvalues j) ^ (((Finset.univ.erase i).card : ℝ)⁻¹)) ^
        ((Finset.univ.erase i).card : ℝ) = ∏ j ∈ Finset.univ.erase i, hH.eigenvalues j := by
      rw [← Real.rpow_mul hX, inv_mul_cancel₀ (ne_of_gt hcp), Real.rpow_one]
    have e2 : ((∏ j ∈ Finset.univ.erase i, hH.eigenvalues j) ^ (((Finset.univ.erase i).card : ℝ)⁻¹)) ^
        ((Finset.univ.erase i).card : ℝ) ≤
        ((∑ j ∈ Finset.univ.erase i, hH.eigenvalues j) / ((Finset.univ.erase i).card : ℝ)) ^
          ((Finset.univ.erase i).card : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hX _) h2 hcp.le
    simp only [Real.rpow_natCast] at e1 e2
    have hamgm : ∏ j ∈ Finset.univ.erase i, hH.eigenvalues j ≤
        ((∑ j ∈ Finset.univ.erase i, hH.eigenvalues j) / ((Finset.univ.erase i).card : ℝ)) ^
          (Finset.univ.erase i).card := by rw [← e1]; exact e2
    rw [hcard] at hamgm
    have hsumle : ∑ j ∈ Finset.univ.erase i, hH.eigenvalues j ≤ ∑ j, ∑ k, Complex.normSq (T k j) := by
      rw [← hsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
        fun j _ _ => hμn j
    have hdiv : (∑ j ∈ Finset.univ.erase i, hH.eigenvalues j) / ((n - 1 : ℕ) : ℝ) ≤
        (∑ j, ∑ k, Complex.normSq (T k j)) / ((n - 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hcpos, div_mul_cancel₀ _ (ne_of_gt hcpos)]
      exact hsumle
    calc ∏ j ∈ Finset.univ.erase i, hH.eigenvalues j
        ≤ ((∑ j ∈ Finset.univ.erase i, hH.eigenvalues j) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) := hamgm
      _ ≤ ((∑ j, ∑ k, Complex.normSq (T k j)) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) :=
          pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun j _ => hμn j) hcpos.le) hdiv _
  · rw [not_lt] at hden
    have h0 : ((∑ j, ∑ k, Complex.normSq (T k j)) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) = 0 :=
      le_antisymm hden hdenn
    rw [h0, div_zero]
    exact hμn i
