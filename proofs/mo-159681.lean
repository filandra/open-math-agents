import OMAStatements.S_mo_159681

open MvPolynomial OMA.S_mo_159681

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159681.main) := by
  intro h
  set f : MvPolynomial (Fin 3) ℤ := X 0 ^ 4 + X 1 ^ 3 * X 2 with hf
  -- homogeneity
  have hhom : f.IsHomogeneous 4 := by
    rw [hf]
    refine IsHomogeneous.add ?_ ?_
    · simpa using (isHomogeneous_X ℤ (0 : Fin 3)).pow 4
    · simpa using ((isHomogeneous_X ℤ (1 : Fin 3)).pow 3).mul (isHomogeneous_X ℤ (2 : Fin 3))
  -- irreducibility via Eisenstein on finSuccEquiv
  have e1 : MvPolynomial.finSuccEquiv ℤ 2 (X 1) = Polynomial.C (X 0) := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl]
    exact @MvPolynomial.finSuccEquiv_X_succ ℤ _ 2 0
  have e2 : MvPolynomial.finSuccEquiv ℤ 2 (X 2) = Polynomial.C (X 1) := by
    rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl]
    exact @MvPolynomial.finSuccEquiv_X_succ ℤ _ 2 1
  have e0 : MvPolynomial.finSuccEquiv ℤ 2 (X 0) = Polynomial.X :=
    MvPolynomial.finSuccEquiv_X_zero
  have hF : MvPolynomial.finSuccEquiv ℤ 2 (X 0 ^ 4 + X 1 ^ 3 * X 2)
      = Polynomial.X ^ 4 + Polynomial.C (X 0 ^ 3 * X 1) := by
    simp [map_add, map_pow, map_mul, e0, e1, e2]
  have hirrF : Irreducible (Polynomial.X ^ 4 + Polynomial.C (X 0 ^ 3 * X 1) :
      Polynomial (MvPolynomial (Fin 2) ℤ)) := by
    set F : Polynomial (MvPolynomial (Fin 2) ℤ) := Polynomial.X ^ 4 + Polynomial.C (X 0 ^ 3 * X 1)
      with hFdef
    -- prime element X 1 in MvPolynomial (Fin 2) ℤ
    have hprimeX0 : Prime (X 0 : MvPolynomial (Fin 2) ℤ) := by
      have hh : Prime (MvPolynomial.finSuccEquiv ℤ 1 (X 0)) := by
        rw [MvPolynomial.finSuccEquiv_X_zero]
        exact Polynomial.prime_X
      exact (MulEquiv.prime_iff (e := (MvPolynomial.finSuccEquiv ℤ 1).toRingEquiv.toMulEquiv)).mp hh
    have hprimeX1 : Prime (X 1 : MvPolynomial (Fin 2) ℤ) := by
      have hren : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (X 0 : MvPolynomial (Fin 2) ℤ) = X 1 := by
        rw [MvPolynomial.rename_X]; simp
      rw [← hren]
      exact (MulEquiv.prime_iff
        (e := (MvPolynomial.renameEquiv ℤ (Equiv.swap (0 : Fin 2) 1)).toRingEquiv.toMulEquiv)).mpr
        hprimeX0
    have hP : (Ideal.span {X 1} : Ideal (MvPolynomial (Fin 2) ℤ)).IsPrime :=
      (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 1)).mpr hprimeX1
    have hmonic : F.Monic := by
      rw [hFdef]
      exact Polynomial.monic_X_pow_add_C _ (show (4:ℕ) ≠ 0 by norm_num)
    have hdeg : F.degree = 4 := by
      rw [hFdef, Polynomial.degree_add_eq_left_of_degree_lt (p := Polynomial.X ^ 4)
        (q := Polynomial.C (X 0 ^ 3 * X 1))]
      · simp
      · simp
    have hcoeff0 : F.coeff 0 = X 0 ^ 3 * X 1 := by
      rw [hFdef, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        if_neg (show (0:ℕ) ≠ 4 by norm_num), zero_add, Polynomial.coeff_C_zero]
    apply Polynomial.irreducible_of_eisenstein_criterion hP
    · rw [hmonic.leadingCoeff]
      intro h1
      exact hP.ne_top (by rw [Ideal.eq_top_iff_one]; exact h1)
    · intro n hn
      rw [hdeg] at hn
      have hn' : n < 4 := WithBot.coe_lt_coe.mp hn
      rw [hFdef]
      by_cases hn0 : n = 0
      · subst hn0
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by norm_num : (0:ℕ) ≠ 4),
          Polynomial.coeff_C_zero, add_zero]
        exact Ideal.mem_span_singleton.mpr ⟨X 0 ^ 3, by ring⟩
      · have hn4 : n ≠ 4 := by omega
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, hn4, if_false, Polynomial.coeff_C,
          hn0, if_false, add_zero]
        exact Ideal.zero_mem _
    · rw [hdeg]; norm_num
    · rw [hcoeff0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      intro hdvd
      have hX1 : (X 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 := MvPolynomial.X_ne_zero 1
      obtain ⟨q, hq⟩ := hdvd
      have hcancel : (X 1 : MvPolynomial (Fin 2) ℤ) ∣ X 0 ^ 3 := by
        have h2 : (X 1 : MvPolynomial (Fin 2) ℤ) * X 0 ^ 3 = X 1 * (X 1 * q) := by
          linear_combination hq
        exact ⟨q, mul_left_cancel₀ hX1 h2⟩
      have hev : (0 : ℤ) ∣ (1 : ℤ) := by
        have hd := map_dvd (MvPolynomial.eval (R := ℤ) ![1, 0]) hcancel
        simpa [MvPolynomial.eval_X] using hd
      exact absurd (zero_dvd_iff.mp hev) one_ne_zero
    · exact hmonic.isPrimitive
  have hirr : Irreducible f := by
    rw [hf]
    refine (MulEquiv.irreducible_iff
      (f := (MvPolynomial.finSuccEquiv ℤ 2).toRingEquiv.toMulEquiv)).mp ?_
    show Irreducible (MvPolynomial.finSuccEquiv ℤ 2 (X 0 ^ 4 + X 1 ^ 3 * X 2))
    rw [hF]
    exact hirrF
  obtain ⟨C, hC, hprop⟩ := h f 4 hirr hhom (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt C
  obtain ⟨p, hpn, hpp⟩ := Nat.exists_infinite_primes n
  have hCp : C < (p : ℝ) := lt_of_lt_of_le hn (by exact_mod_cast hpn)
  have hle := hprop p 3 hpp (by norm_num)
  norm_num at hle
  -- counting lower bound
  have hp0 : 0 < p := hpp.pos
  have hlt1 : ∀ x : Fin (p ^ 2), p * x.val < p ^ 3 := by
    intro x
    calc p * x.val < p * p ^ 2 := Nat.mul_lt_mul_of_pos_left x.isLt hp0
      _ = p ^ 3 := by ring
  have hdvd : ∀ w : Fin (p ^ 2) × Fin (p ^ 2) × Fin (p ^ 3),
      (p ^ 3 : ℤ) ∣ MvPolynomial.eval
        (fun i => ((![⟨p * w.1.val, hlt1 w.1⟩, ⟨p * w.2.1.val, hlt1 w.2.1⟩, w.2.2] i).val : ℤ)) f := by
    intro ⟨x, y, z⟩
    have hev : MvPolynomial.eval
        (fun i => ((![⟨p * x.val, hlt1 x⟩, ⟨p * y.val, hlt1 y⟩, z] i).val : ℤ)) f
        = (p * x.val : ℤ) ^ 4 + (p * y.val : ℤ) ^ 3 * z.val := by
      rw [hf]
      simp [MvPolynomial.eval_X, map_add, map_pow, map_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hev]
    exact ⟨p * x.val ^ 4 + y.val ^ 3 * z.val, by ring⟩
  have hcount : p ^ 7 ≤ rho f (p ^ 3) := by
    show p ^ 7 ≤ Nat.card {v : Fin 3 → Fin (p ^ 3) //
      (p ^ 3 : ℤ) ∣ MvPolynomial.eval (fun i => ((v i).val : ℤ)) f}
    have hinj : Function.Injective (fun w : Fin (p ^ 2) × Fin (p ^ 2) × Fin (p ^ 3) =>
        (⟨![⟨p * w.1.val, hlt1 w.1⟩, ⟨p * w.2.1.val, hlt1 w.2.1⟩, w.2.2], hdvd w⟩ :
          {v : Fin 3 → Fin (p ^ 3) //
            (p ^ 3 : ℤ) ∣ MvPolynomial.eval (fun i => ((v i).val : ℤ)) f})) := by
      intro a b hab
      obtain ⟨xa, ya, za⟩ := a
      obtain ⟨xb, yb, zb⟩ := b
      simp only [Subtype.mk.injEq] at hab
      have h0 := congrFun hab 0
      have h1 := congrFun hab 1
      have h2 := congrFun hab 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Fin.ext_iff] at h0 h1 h2
      have hx : xa = xb := Fin.ext (Nat.eq_of_mul_eq_mul_left hp0 h0)
      have hy : ya = yb := Fin.ext (Nat.eq_of_mul_eq_mul_left hp0 h1)
      simp only [Prod.mk.injEq]
      exact ⟨hx, hy, Fin.ext h2⟩
    calc p ^ 7 = Nat.card (Fin (p ^ 2) × Fin (p ^ 2) × Fin (p ^ 3)) := by
          simp [Nat.card_prod, Nat.card_fin]; ring
      _ ≤ Nat.card {v : Fin 3 → Fin (p ^ 3) //
            (p ^ 3 : ℤ) ∣ MvPolynomial.eval (fun i => ((v i).val : ℤ)) f} :=
          Nat.card_le_card_of_injective _ hinj
  have h6 : (0 : ℝ) < (p : ℝ) ^ 6 := pow_pos (by exact_mod_cast hp0) 6
  have hlt : C * (p : ℝ) ^ 6 < (p : ℝ) ^ 7 := by
    calc C * (p : ℝ) ^ 6 < (p : ℝ) * (p : ℝ) ^ 6 := mul_lt_mul_of_pos_right hCp h6
      _ = (p : ℝ) ^ 7 := by ring
  have h7 : (p : ℝ) ^ 7 ≤ (rho f (p ^ 3) : ℝ) := by exact_mod_cast hcount
  linarith
