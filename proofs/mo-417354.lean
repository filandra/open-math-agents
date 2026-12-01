import OMAStatements.S_mo_417354

open Polynomial

noncomputable section

private instance : Fact (Irreducible (X ^ 2 + X + 1 : Polynomial (ZMod 2))) := by
  refine ⟨Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_⟩
  · have hnat : (X ^ 2 + X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by
      compute_degree <;> decide
    rw [hnat]
    decide
  · intro x
    fin_cases x
    · show ¬ ((X ^ 2 + X + 1 : Polynomial (ZMod 2)).eval (0 : ZMod 2) = 0)
      simp [eval, eval₂_add, eval₂_pow, eval₂_X, eval₂_one]
    · show ¬ ((X ^ 2 + X + 1 : Polynomial (ZMod 2)).eval (1 : ZMod 2) = 0)
      simp [eval, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] <;> decide

private abbrev F : Type := AdjoinRoot (X ^ 2 + X + 1 : Polynomial (ZMod 2))

private abbrev K : Subfield F := (algebraMap (ZMod 2) F).fieldRange

private def c (p : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) : F :=
  algebraMap (ZMod 2) F (Multiplicative.toAdd p.1) +
    AdjoinRoot.root (X ^ 2 + X + 1 : Polynomial (ZMod 2)) *
      algebraMap (ZMod 2) F (Multiplicative.toAdd p.2)

private def M (p : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    Matrix (Fin 2) (Fin 2) F :=
  !![1, c p; 0, 1]

private def ρ : (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) →* GL (Fin 2) F where
  toFun p := (Matrix.isUnit_iff_isUnit_det (M p)).mpr (by simp [M, Matrix.det_fin_two]) |>.unit
  map_one' := by
    apply Units.ext
    rw [IsUnit.unit_spec]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, c, Matrix.one_apply]
  map_mul' p q := by
    apply Units.ext
    rw [IsUnit.unit_spec, Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, c, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, map_add] <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417354.main) := by
  intro h
  have finK : Finite ↥K :=
    Finite.of_surjective
      (fun x : ZMod 2 => ⟨algebraMap (ZMod 2) F x, RingHom.mem_fieldRange_self _ x⟩)
      (by
        rintro ⟨y, hy⟩
        obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.mp hy
        exact ⟨x, Subtype.ext hx⟩)
  have hρ : ∀ p, (ρ p : Matrix (Fin 2) (Fin 2) F) = M p := fun p => IsUnit.unit_spec _
  have htrace : ∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2),
      Matrix.trace ((ρ x : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) ∈ K := by
    intro x
    have ht : Matrix.trace ((ρ x : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1 + 1 := by
      rw [hρ]
      simp [Matrix.trace, Fin.sum_univ_two, M, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    rw [ht]
    exact K.add_mem K.one_mem K.one_mem
  obtain ⟨g, hg⟩ := h _ F K finK 2 ρ htrace
  -- root is not in K
  have hroot : AdjoinRoot.root (X ^ 2 + X + 1 : Polynomial (ZMod 2)) ∉ K := by
    rintro ⟨x, hx⟩
    have h0 : aeval (AdjoinRoot.root (X ^ 2 + X + 1 : Polynomial (ZMod 2)))
        (X ^ 2 + X + 1 : Polynomial (ZMod 2)) = 0 := by
      rw [aeval_def, AdjoinRoot.algebraMap_eq, eval₂_eq_eval_map]
      exact AdjoinRoot.isRoot_root _
    rw [← hx, aeval_algebraMap_apply_eq_algebraMap_eval] at h0
    have he : ∀ x : ZMod 2, (X ^ 2 + X + 1 : Polynomial (ZMod 2)).eval x = 1 := by
      intro x
      fin_cases x
      · show (X ^ 2 + X + 1 : Polynomial (ZMod 2)).eval (0 : ZMod 2) = 1
        simp [eval, eval₂_add, eval₂_pow, eval₂_X, eval₂_one]
      · show (X ^ 2 + X + 1 : Polynomial (ZMod 2)).eval (1 : ZMod 2) = 1
        simp [eval, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] <;> decide
    rw [he] at h0
    have h0' : (algebraMap (ZMod 2) F) 1 = (algebraMap (ZMod 2) F) 0 := by
      rw [map_zero]
      exact h0
    exact one_ne_zero (RingHom.injective (algebraMap (ZMod 2) F) h0')
  -- the two group elements
  set x₁ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
    (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0) with hx₁
  set x₂ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
    (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) with hx₂
  have hc1 : c x₁ = 1 := by simp [c, hx₁]
  have hc2 : c x₂ = AdjoinRoot.root (X ^ 2 + X + 1 : Polynomial (ZMod 2)) := by simp [c, hx₂]
  -- P := ↑(g * ρ x₁ * g⁻¹), Q := ↑(g * ρ x₂ * g⁻¹)
  have e1 : (g * ρ x₁ * g⁻¹) * g = g * ρ x₁ := by simp [mul_assoc]
  have e2 : (g * ρ x₂ * g⁻¹) * g = g * ρ x₂ := by simp [mul_assoc]
  have hPG : (↑(g * ρ x₁ * g⁻¹) : Matrix (Fin 2) (Fin 2) F) * (↑g : Matrix (Fin 2) (Fin 2) F) =
      (↑g : Matrix (Fin 2) (Fin 2) F) * M x₁ := by
    rw [← Units.val_mul, e1, Units.val_mul, hρ]
  have hQG : (↑(g * ρ x₂ * g⁻¹) : Matrix (Fin 2) (Fin 2) F) * (↑g : Matrix (Fin 2) (Fin 2) F) =
      (↑g : Matrix (Fin 2) (Fin 2) F) * M x₂ := by
    rw [← Units.val_mul, e2, Units.val_mul, hρ]
  -- R := P - 1, S := Q - 1
  set R : Matrix (Fin 2) (Fin 2) F := ↑(g * ρ x₁ * g⁻¹) - 1 with hR
  set S : Matrix (Fin 2) (Fin 2) F := ↑(g * ρ x₂ * g⁻¹) - 1 with hS
  have hRK : ∀ i j, R i j ∈ K := fun i j => by
    refine K.sub_mem (hg x₁ i j) ?_
    rw [Matrix.one_apply]
    split
    · exact K.one_mem
    · exact K.zero_mem
  have hSK : ∀ i j, S i j ∈ K := fun i j => by
    refine K.sub_mem (hg x₂ i j) ?_
    rw [Matrix.one_apply]
    split
    · exact K.one_mem
    · exact K.zero_mem
  have hMdiff : M x₂ - 1 = (AdjoinRoot.root (X ^ 2 + X + 1 : Polynomial (ZMod 2))) • (M x₁ - 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.one_apply, Matrix.smul_apply, Matrix.sub_apply, hc1, hc2,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have h1 : R * (↑g : Matrix (Fin 2) (Fin 2) F) =
      (↑g : Matrix (Fin 2) (Fin 2) F) * (M x₁ - 1) := by
    rw [hR, sub_mul, hPG, one_mul, mul_sub, mul_one]
  have h2 : S * (↑g : Matrix (Fin 2) (Fin 2) F) =
      (↑g : Matrix (Fin 2) (Fin 2) F) * (M x₂ - 1) := by
    rw [hS, sub_mul, hQG, one_mul, mul_sub, mul_one]
  have key : S * (↑g : Matrix (Fin 2) (Fin 2) F) =
      (AdjoinRoot.root (X ^ 2 + X + 1 : Polynomial (ZMod 2))) • (R * (↑g : Matrix (Fin 2) (Fin 2) F)) := by
    rw [h2, h1, hMdiff, mul_smul_comm]
  -- (S - root • R) * G = 0, and G is right-invertible, so S = root • R
  have hGH : (↑g : Matrix (Fin 2) (Fin 2) F) * (↑(g⁻¹) : Matrix (Fin 2) (Fin 2) F) = 1 := by
    rw [← Units.val_mul]
    simpa using congrArg Units.val (Units.mul_inv g)
  have hSR : S = (AdjoinRoot.root (X ^ 2 + X + 1 : Polynomial (ZMod 2))) • R := by
    have h0 : (S - (AdjoinRoot.root (X ^ 2 + X + 1 : Polynomial (ZMod 2))) • R) *
        (↑g : Matrix (Fin 2) (Fin 2) F) = 0 := by
      rw [sub_mul, key, ← smul_mul_assoc, sub_self]
    have hX : S - (AdjoinRoot.root (X ^ 2 + X + 1 : Polynomial (ZMod 2))) • R = 0 := by
      have h2 : S - (AdjoinRoot.root (X ^ 2 + X + 1 : Polynomial (ZMod 2))) • R =
          (S - (AdjoinRoot.root (X ^ 2 + X + 1 : Polynomial (ZMod 2))) • R) *
            (↑g : Matrix (Fin 2) (Fin 2) F) * (↑(g⁻¹) : Matrix (Fin 2) (Fin 2) F) := by
        rw [mul_assoc, hGH, mul_one]
      rw [h2, h0, zero_mul]
    exact sub_eq_zero.mp hX
  -- R ≠ 0
  have hRne : R ≠ 0 := by
    intro hR0
    have hP1 : (↑(g * ρ x₁ * g⁻¹) : Matrix (Fin 2) (Fin 2) F) = 1 := by
      rw [hR] at hR0
      exact sub_eq_zero.mp hR0
    have hu : g * ρ x₁ * g⁻¹ = 1 := Units.ext hP1
    have hρ1 : ρ x₁ = 1 := by
      calc ρ x₁ = g⁻¹ * (g * ρ x₁ * g⁻¹) * g := by simp [mul_assoc]
        _ = g⁻¹ * 1 * g := by rw [hu]
        _ = 1 := by simp
    have hM1 : M x₁ = 1 := by
      rw [← hρ x₁, hρ1]
      rfl
    have h01 : M x₁ 0 1 = (1 : Matrix (Fin 2) (Fin 2) F) 0 1 := by rw [hM1]
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hc1,
      Matrix.one_apply, ne_eq, not_false_eq_true] at h01
    exact one_ne_zero h01
  -- pick a nonzero entry of R
  obtain ⟨i, j, hRij⟩ : ∃ i j, R i j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hRne (Matrix.ext fun i j => hcon i j)
  have hSij : S i j = AdjoinRoot.root (X ^ 2 + X + 1 : Polynomial (ZMod 2)) * R i j := by
    rw [hSR]
    simp [Matrix.smul_apply]
  have hrootK : AdjoinRoot.root (X ^ 2 + X + 1 : Polynomial (ZMod 2)) ∈ K := by
    have hrt : AdjoinRoot.root (X ^ 2 + X + 1 : Polynomial (ZMod 2)) = S i j * (R i j)⁻¹ := by
      calc AdjoinRoot.root (X ^ 2 + X + 1 : Polynomial (ZMod 2))
          = AdjoinRoot.root (X ^ 2 + X + 1 : Polynomial (ZMod 2)) * (R i j * (R i j)⁻¹) := by
            rw [mul_inv_cancel₀ hRij, mul_one]
        _ = S i j * (R i j)⁻¹ := by rw [← mul_assoc, ← hSij]
    rw [hrt]
    exact K.mul_mem (hSK i j) (K.inv_mem (hRK i j))
  exact hroot hrootK
