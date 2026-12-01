import OMAStatements.S_mo_346123

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_346123.main := by
  intro p hp x
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  by_cases h : (p : ℤ) ∣ x
  · obtain ⟨y, hy⟩ := h
    subst hy
    have hg : (Int.gcd ((p : ℤ) * y) (p : ℤ) : ℤ) = (p : ℤ) :=
      Int.gcd_eq_right (by positivity) (⟨y, rfl⟩)
    have hdiv : ((p : ℤ) ^ 2) / (Int.gcd ((p : ℤ) * y) (p : ℤ) : ℤ) = (p : ℤ) := by
      rw [hg, pow_two]
      exact Int.mul_ediv_cancel_left _ hp0
    refine ⟨!![1, 0; -y, 1], 1, ?_, ?_, ?_⟩
    · have hd : (!![1, 0; -y, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
        rw [Matrix.det_fin_two]; simp
      rw [hd]; exact isUnit_one
    · rw [Matrix.det_one]; exact isUnit_one
    · rw [Matrix.mul_one, hdiv, hg]
      have key : !![1, 0; -y, 1] * !![(p : ℤ), 0; (p : ℤ) * y, (p : ℤ)] =
          !![(p : ℤ), 0; 0, (p : ℤ)] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> try ring
      rw [key]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  · have hg1 : (Int.gcd x (p : ℤ) : ℤ) = 1 := by
      have hdvd : (Int.gcd x (p : ℤ) : ℤ) ∣ (p : ℤ) := Int.gcd_dvd_right _ _
      have hdvd' : Int.gcd x (p : ℤ) ∣ p := by
        rwa [Int.natCast_dvd_natCast] at hdvd
      rcases hp.eq_one_or_self_of_dvd _ hdvd' with h1 | h1
      · exact_mod_cast h1
      · exfalso
        have h2 : (Int.gcd x (p : ℤ) : ℤ) ∣ x := Int.gcd_dvd_left _ _
        rw [h1] at h2
        exact h h2
    have hb : x * Int.gcdA x (p : ℤ) + (p : ℤ) * Int.gcdB x (p : ℤ) = 1 := by
      have hthis := Int.gcd_eq_gcd_ab x (p : ℤ)
      rw [hg1] at hthis
      exact hthis.symm
    have hdiv : ((p : ℤ) ^ 2) / (Int.gcd x (p : ℤ) : ℤ) = (p : ℤ) ^ 2 := by
      rw [hg1]; exact Int.ediv_one _
    set a := Int.gcdA x (p : ℤ) with ha
    set b := Int.gcdB x (p : ℤ) with hb'
    refine ⟨!![b, a; -x, (p : ℤ)], !![1, -(a * (p : ℤ)); 0, 1], ?_, ?_, ?_⟩
    · have hd : (!![b, a; -x, (p : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
        rw [Matrix.det_fin_two]
        simp
        linear_combination hb
      rw [hd]; exact isUnit_one
    · have hd : (!![1, -(a * (p : ℤ)); 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
        rw [Matrix.det_fin_two]; simp
      rw [hd]; exact isUnit_one
    · rw [hdiv, hg1]
      have key1 : !![b, a; -x, (p : ℤ)] * !![(p : ℤ), 0; x, (p : ℤ)] =
          !![1, a * (p : ℤ); 0, (p : ℤ) ^ 2] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        any_goals (linear_combination hb)
        all_goals ring
      have key2 : !![1, a * (p : ℤ); 0, (p : ℤ) ^ 2] * !![1, -(a * (p : ℤ)); 0, 1] =
          !![1, 0; 0, (p : ℤ) ^ 2] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> try ring
      rw [key1, key2]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
