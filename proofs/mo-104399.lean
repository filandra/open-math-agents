import OMAStatements.S_mo_104399

theorem OMA.solution : type_of% @OMA.S_mo_104399.main := by
  intro p inst
  have hp : p.Prime := inst.out
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hppos : 0 < (p : ℝ) := by linarith
  set r : ℝ := ((p : ℝ) ^ ((1 : ℝ) / p))⁻¹ with hr_def
  have hr0 : 0 ≤ r := inv_nonneg.mpr (Real.rpow_nonneg hppos.le _)
  have hr1 : r < 1 := by
    have h1 : 1 < (p : ℝ) ^ ((1 : ℝ) / p) :=
      Real.one_lt_rpow hp1 (by positivity : (0 : ℝ) < 1 / p)
    rw [hr_def]
    exact inv_lt_one_iff₀.mpr (Or.inr h1)
  have hgeom : Summable (fun n : ℕ => (p : ℝ) * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hle : ∀ n : ℕ, n / p ≤ padicValNat p n.factorial := by
    intro n
    have hlog : Nat.log p n < n + 2 := lt_of_le_of_lt (Nat.log_le_self p n) (by omega)
    have hmem : (1 : ℕ) ∈ Finset.Ico 1 (n + 2) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have h1 : n / p ^ 1 ≤ ∑ i ∈ Finset.Ico 1 (n + 2), n / p ^ i :=
      Finset.single_le_sum (f := fun i : ℕ => n / p ^ i) (fun i _ => Nat.zero_le _) hmem
    rw [pow_one] at h1
    exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero n)).mp
      ((Nat.Prime.pow_dvd_factorial_iff hp hlog).mpr h1)
  have hbound : ∀ n : ℕ, ‖((-1 : ℚ_[p]) ^ n * (n.factorial : ℚ_[p]))‖ ≤ (p : ℝ) * r ^ n := by
    intro n
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hn0 : (n.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [Padic.norm_eq_zpow_neg_valuation hn0, Padic.valuation_natCast]
    have hv := hle n
    have hexp : ((-(padicValNat p n.factorial : ℤ) : ℤ) : ℝ) ≤ 1 - (n : ℝ) / p := by
      have hdiv' : (p : ℝ) * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.div_add_mod n p
      have hmod' : ((n % p : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast Nat.mod_lt n hp.pos
      have hv' : ((n / p : ℕ) : ℝ) ≤ ((padicValNat p n.factorial : ℕ) : ℝ) := by
        exact_mod_cast hv
      have hcast : ((-(padicValNat p n.factorial : ℤ) : ℤ) : ℝ)
          = -((padicValNat p n.factorial : ℕ) : ℝ) := by
        rw [Int.cast_neg, Int.cast_natCast]
      rw [hcast]
      have h2 : (n : ℝ) / p < ((n / p : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hppos]
        linarith
      linarith
    have hstep3 : (p : ℝ) ^ (1 - (n : ℝ) / p) = (p : ℝ) * r ^ n := by
      have e : (1 : ℝ) - (n : ℝ) / p = 1 + (-(n : ℝ) / p) := by ring
      rw [e, Real.rpow_add hppos, Real.rpow_one]
      congr 1
      have e2 : -(n : ℝ) / p = ((1 : ℝ) / p) * (-(n : ℝ)) := by ring
      rw [e2, Real.rpow_mul hppos.le, Real.rpow_neg (Real.rpow_nonneg hppos.le _),
        Real.rpow_natCast, ← inv_pow, hr_def]
    calc (p : ℝ) ^ (-(padicValNat p n.factorial : ℤ))
        = (p : ℝ) ^ (((-(padicValNat p n.factorial : ℤ) : ℤ) : ℝ)) :=
          (Real.rpow_intCast _ _).symm
      _ ≤ (p : ℝ) ^ (1 - (n : ℝ) / p) :=
          Real.rpow_le_rpow_of_exponent_le hp1.le hexp
      _ = (p : ℝ) * r ^ n := hstep3
  have hsum : Summable (fun n : ℕ => (-1 : ℚ_[p]) ^ n * (n.factorial : ℚ_[p])) :=
    hgeom.of_norm_bounded hbound
  exact ⟨∑' n, (-1 : ℚ_[p]) ^ n * (n.factorial : ℚ_[p]), hsum.hasSum⟩
