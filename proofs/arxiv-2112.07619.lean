import OMAStatements.S_arxiv_2112_07619

open OMA.S_arxiv_2112_07619
open Polynomial

set_option maxHeartbeats 4000000 in

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_07619.main := by
  have charpoly_eq : A.charpoly = X ^ 4 - 2 * X ^ 3 - 2 * X ^ 2 - 2 * X + 1 := by
    rw [Matrix.charpoly, Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.det_fin_three]
    have e0 : Fin.succAbove (1 : Fin 4) (0 : Fin 3) = (0 : Fin 4) := by decide
    have e1 : Fin.succAbove (1 : Fin 4) (1 : Fin 3) = (2 : Fin 4) := by decide
    have e2 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = (3 : Fin 4) := by decide
    simp [Matrix.charmatrix, A, e0, e1, e2]
    ring

  have lam_root : lam ^ 4 - 2 * lam ^ 3 - 2 * lam ^ 2 - 2 * lam + 1 = 0 := by
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hφpos : (0 : ℝ) < φ := by unfold φ; positivity
    have hφ : φ ^ 2 = φ + 1 := by unfold φ; nlinarith [hs5]
    have hsq : (Real.sqrt φ) ^ 2 = φ := Real.sq_sqrt (le_of_lt hφpos)
    have h1 : lam ^ 2 = 2 * φ * lam - 1 := by unfold lam; nlinarith [hφ, hsq]
    linear_combination (lam ^ 2 + (2 * φ - 2) * lam + (4 * φ ^ 2 - 4 * φ - 3)) * h1 + (8 * φ * lam - 4) * hφ

  have spectral_bound : ∀ z : ℂ, z ^ 4 - 2 * z ^ 3 - 2 * z ^ 2 - 2 * z + 1 = 0 → ‖z‖ ≤ lam := by
    intro z h
    have hz0 : z ≠ 0 := by
      intro hz
      rw [hz] at h
      norm_num at h
    have hdiv : z ^ 2 - 2 * z - 2 - 2 * z⁻¹ + z⁻¹ ^ 2 = 0 := by
      field_simp [hz0]
      linear_combination h
    have hw : (z + z⁻¹) ^ 2 - 2 * (z + z⁻¹) - 4 = 0 := by
      have e1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
      linear_combination hdiv + 2 * e1
    have hw2 : (z + z⁻¹ - 1) ^ 2 = (5 : ℂ) := by linear_combination hw
    have h5c : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = (5 : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have hprod : (z + z⁻¹ - 1 - (Real.sqrt 5 : ℂ)) * (z + z⁻¹ - 1 + (Real.sqrt 5 : ℂ)) = 0 := by
      linear_combination hw2 - h5c
    have hzw : z * (z + z⁻¹) = z ^ 2 + 1 := by
      have e1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
      linear_combination e1
    have hz2 : z ^ 2 - (z + z⁻¹) * z + 1 = 0 := by linear_combination -hzw
    have hφpos : (0 : ℝ) < φ := by unfold φ; positivity
    have hφ1 : (1 : ℝ) ≤ φ := by
      unfold φ
      have h6 : (1 : ℝ) ≤ Real.sqrt 5 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hlam1 : (1 : ℝ) ≤ lam := by
      unfold lam
      have := Real.sqrt_nonneg φ
      linarith
    -- real identity used in case 1
    have hreal : ((1 + Real.sqrt 5) + Real.sqrt (2 * (1 + Real.sqrt 5))) / 2 = lam := by
      have h1 : (1 : ℝ) + Real.sqrt 5 = 2 * φ := by unfold φ; ring
      have h2 : Real.sqrt (2 * (1 + Real.sqrt 5)) = 2 * Real.sqrt φ := by
        rw [show 2 * (1 + Real.sqrt 5) = 4 * φ from by rw [h1]; ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
      rw [h2, h1]
      unfold lam
      ring
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by simp
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hprod with hw1 | hw1'
    · -- case w = 1 + √5
      have hww : z + z⁻¹ = 1 + (Real.sqrt 5 : ℂ) := by linear_combination hw1
      have hww' : z + z⁻¹ = ((1 + Real.sqrt 5 : ℝ) : ℂ) := by rw [hww]; push_cast; ring
      set u := 2 * z - (z + z⁻¹) with hudef
      have hu2 : u ^ 2 = (z + z⁻¹) ^ 2 - 4 := by
        rw [hudef]
        linear_combination 4 * hz2
      have hu2' : u ^ 2 = 2 * (z + z⁻¹) := by linear_combination hu2 + hw
      rw [hww] at hu2'
      have hc : u ^ 2 = ((2 * (1 + Real.sqrt 5) : ℝ) : ℂ) := by
        rw [hu2']
        push_cast
        ring
      have hcpos : (0 : ℝ) < 2 * (1 + Real.sqrt 5) := by positivity
      have hsq : ((Real.sqrt (2 * (1 + Real.sqrt 5)) : ℝ) : ℂ) ^ 2 = ((2 * (1 + Real.sqrt 5) : ℝ) : ℂ) :=
        by exact_mod_cast Real.sq_sqrt (le_of_lt hcpos)
      have hprod2 : (u - (Real.sqrt (2 * (1 + Real.sqrt 5)) : ℂ)) *
          (u + (Real.sqrt (2 * (1 + Real.sqrt 5)) : ℂ)) = 0 := by
        linear_combination hc - hsq
      have hzn : z = ((z + z⁻¹) + u) / 2 := by rw [hudef]; ring
      have e1 : ‖((1 + Real.sqrt 5 : ℝ) : ℂ)‖ = 1 + Real.sqrt 5 := by
        have hh : ‖((1 + Real.sqrt 5 : ℝ) : ℂ)‖ = |(1 + Real.sqrt 5 : ℝ)| := RCLike.norm_ofReal _
        rw [hh, abs_of_pos (by positivity)]
      have e2 : ‖((Real.sqrt (2 * (1 + Real.sqrt 5)) : ℝ) : ℂ)‖ = Real.sqrt (2 * (1 + Real.sqrt 5)) := by
        have hh : ‖((Real.sqrt (2 * (1 + Real.sqrt 5)) : ℝ) : ℂ)‖ =
            |Real.sqrt (2 * (1 + Real.sqrt 5))| := RCLike.norm_ofReal _
        rw [hh, abs_of_nonneg (Real.sqrt_nonneg _)]
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hprod2 with hu | hu
      · have hu' : u = (Real.sqrt (2 * (1 + Real.sqrt 5)) : ℂ) := by linear_combination hu
        rw [hzn, hww', hu']
        rw [norm_div, hnorm2]
        have hn := norm_add_le (((1 + Real.sqrt 5 : ℝ) : ℂ)) ((Real.sqrt (2 * (1 + Real.sqrt 5)) : ℝ) : ℂ)
        rw [e1, e2] at hn
        linarith [hn, hreal]
      · have hu' : u = -(Real.sqrt (2 * (1 + Real.sqrt 5)) : ℂ) := by linear_combination hu
        rw [hzn, hww', hu']
        show ‖(((1 + Real.sqrt 5 : ℝ) : ℂ) - ((Real.sqrt (2 * (1 + Real.sqrt 5)) : ℝ) : ℂ)) / 2‖ ≤ lam
        rw [norm_div, hnorm2]
        have hn := norm_sub_le (((1 + Real.sqrt 5 : ℝ) : ℂ)) ((Real.sqrt (2 * (1 + Real.sqrt 5)) : ℝ) : ℂ)
        rw [e1, e2] at hn
        linarith [hn, hreal]
    · -- case w = 1 - √5
      have hww : z + z⁻¹ = 1 - (Real.sqrt 5 : ℂ) := by linear_combination hw1'
      have hww' : z + z⁻¹ = ((1 - Real.sqrt 5 : ℝ) : ℂ) := by rw [hww]; push_cast; ring
      set u := 2 * z - (z + z⁻¹) with hudef
      have hu2 : u ^ 2 = (z + z⁻¹) ^ 2 - 4 := by
        rw [hudef]
        linear_combination 4 * hz2
      have hu2' : u ^ 2 = 2 * (z + z⁻¹) := by linear_combination hu2 + hw
      rw [hww] at hu2' hu2
      have hc : u ^ 2 = ((2 * (1 - Real.sqrt 5) : ℝ) : ℂ) := by
        rw [hu2']
        push_cast
        ring
      have hcneg : 2 * (1 - Real.sqrt 5) < 0 := by
        have h1 : (1 : ℝ) < Real.sqrt 5 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith
      have hconj : star (u ^ 2) = (star u) ^ 2 := map_pow (starRingEnd ℂ) u 2
      have hconj2 : (star u) ^ 2 = u ^ 2 := by
        rw [← hconj, hc]
        simp
      have hprod2 : (star u - u) * (star u + u) = 0 := by linear_combination hconj2
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hprod2 with hc1 | hc2
      · -- star u = u → u real → u^2 ≥ 0, contradiction
        exfalso
        have h1 : star u = u := sub_eq_zero.mp hc1
        have h2 : u.im = 0 := by
          have h3 := congrArg Complex.im h1
          simp at h3
          linarith
        have hre : u = ((u.re : ℝ) : ℂ) := by
          rw [← Complex.re_add_im u, h2]
          simp
        rw [hre] at hc
        have hthis : (u.re : ℝ) ^ 2 = 2 * (1 - Real.sqrt 5) := by exact_mod_cast hc
        nlinarith [sq_nonneg u.re, hthis, hcneg]
      · -- star u = -u
        have hcu : star u = -u := by linear_combination hc2
        have hzn : z = ((z + z⁻¹) + u) / 2 := by rw [hudef]; ring
        rw [hzn, hww']
        have hconjw : star ((1 - Real.sqrt 5 : ℝ) : ℂ) = ((1 - Real.sqrt 5 : ℝ) : ℂ) := by simp
        have hnorm1 : ‖(((1 - Real.sqrt 5 : ℝ) : ℂ) + u) / 2‖ = 1 := by
          have h1 : star (((1 - Real.sqrt 5 : ℝ) : ℂ) + u) * (((1 - Real.sqrt 5 : ℝ) : ℂ) + u) =
              (‖((1 - Real.sqrt 5 : ℝ) : ℂ) + u‖ : ℂ) ^ 2 := by
            simpa using RCLike.conj_mul (K := ℂ) (((1 - Real.sqrt 5 : ℝ) : ℂ) + u)
          have e4 : star (((1 - Real.sqrt 5 : ℝ) : ℂ) + u) * (((1 - Real.sqrt 5 : ℝ) : ℂ) + u) = (4 : ℂ) := by
            rw [star_add, hconjw, hcu]
            have hwv : ((1 - Real.sqrt 5 : ℝ) : ℂ) = 1 - (Real.sqrt 5 : ℂ) := by push_cast; ring
            rw [hwv]
            have h4 : (1 - (Real.sqrt 5 : ℂ)) ^ 2 - u ^ 2 = 4 := by linear_combination -hu2
            linear_combination h4
          rw [e4] at h1
          have h2 : ‖((1 - Real.sqrt 5 : ℝ) : ℂ) + u‖ ^ 2 = 4 := by exact_mod_cast h1.symm
          rw [norm_div, hnorm2]
          nlinarith [norm_nonneg (((1 - Real.sqrt 5 : ℝ) : ℂ) + u), h2]
        rw [hnorm1]
        exact hlam1


  exact ⟨charpoly_eq, lam_root, spectral_bound⟩
