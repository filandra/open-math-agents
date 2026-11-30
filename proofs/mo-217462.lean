import OMAStatements.S_mo_217462

theorem OMA.solution : type_of% @OMA.S_mo_217462.main := by
  refine ⟨Multiplicative ℤ, inferInstance, ?_⟩
  intro H _
  refine ⟨fun e => ?_⟩
  -- Step 1: MulAut H is cyclic, hence so is the range of conjugation,
  -- hence H ⧸ center H is cyclic, hence H is commutative.
  haveI hcycAut : IsCyclic (MulAut H) := (MulEquiv.isCyclic e).mpr inferInstance
  have hcycRange : IsCyclic (MonoidHom.range (MulAut.conj (G := H))) := inferInstance
  have hcycQuot : IsCyclic (H ⧸ (MulAut.conj (G := H)).ker) :=
    (MulEquiv.isCyclic (QuotientGroup.quotientKerEquivRange (MulAut.conj (G := H))).symm).mp
      hcycRange
  have hker : (MulAut.conj (G := H)).ker = Subgroup.center H := by
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_center_iff, DFunLike.ext_iff, MulAut.one_apply,
      MulAut.conj_apply]
    constructor
    · intro h x
      have h' := h x
      rw [mul_inv_eq_iff_eq_mul] at h'
      exact h'.symm
    · intro h x
      rw [← h x]
      simp
  have hcycCenter : IsCyclic (H ⧸ Subgroup.center H) :=
    (MulEquiv.isCyclic (QuotientGroup.quotientMulEquivOfEq hker)).mp hcycQuot
  have hcomm : IsMulCommutative H :=
    isMulCommutative_of_isCyclic_quotient_center_self H
  letI : CommGroup H := { ‹Group H› with mul_comm := hcomm.is_comm.comm }
  -- Step 2: inversion is an automorphism of order ≤ 2; ℤ is torsion-free, so it is the identity.
  let ι : MulAut H :=
    { toFun := fun h => h⁻¹
      invFun := fun h => h⁻¹
      left_inv := fun h => inv_inv h
      right_inv := fun h => inv_inv h
      map_mul' := fun a b => mul_inv a b }
  have hι2 : ι * ι = 1 := by
    ext h
    show ι (ι h) = h
    simp [ι]
  have htors : ∀ x : Multiplicative ℤ, x * x = 1 → x = 1 := by
    intro x hx
    obtain ⟨z, rfl⟩ : ∃ z : ℤ, Multiplicative.ofAdd z = x := ⟨Multiplicative.toAdd x, by simp⟩
    have hz : z + z = 0 := Multiplicative.ofAdd.injective
      (show Multiplicative.ofAdd (z + z) = 1 by
        show Multiplicative.ofAdd z * Multiplicative.ofAdd z = 1
        exact hx)
    have hz0 : z = 0 := by omega
    simp [hz0]
  have hι1 : ι = 1 := by
    have h1 : e ι = 1 := htors (e ι) (by rw [← map_mul, hι2, map_one])
    exact e.injective (by rw [h1, map_one])
  have hsq : ∀ h : H, h * h = 1 := by
    intro h
    have h1 : ι h = h := by rw [hι1]; simp
    have h1' : h⁻¹ = h := h1
    calc h * h = h * h⁻¹ := by rw [h1']
      _ = 1 := mul_inv_cancel h
  -- Step 3: case split.
  by_cases htriv : ∀ x : H, x = 1
  · have hsub : ∀ f g : MulAut H, f = g := by
      intro f g
      ext x
      rw [htriv x]
      simp
    have key : ∀ x y : Multiplicative ℤ, x = y := fun x y =>
      (e.apply_symm_apply x).symm.trans
        ((congrArg e (hsub (e.symm x) (e.symm y))).trans (e.apply_symm_apply y))
    exact absurd (key 1 (Multiplicative.ofAdd 1)) (by decide)
  · obtain ⟨a, ha⟩ := not_forall.mp htriv
    by_cases hb : ∃ b : H, b ≠ 1 ∧ b ≠ a
    · obtain ⟨b, hb1, hb2⟩ := hb
      -- Build a nontrivial involution in MulAut H via linear algebra over ZMod 2.
      let V := Additive H
      have h2 : ∀ x : V, 2 • x = 0 := by
        intro x
        refine Additive.toMul.injective ?_
        rw [two_nsmul]
        show Additive.toMul x * Additive.toMul x = 1
        exact hsq _
      letI : Module (ZMod 2) V := AddCommGroup.zmodModule h2
      have ha0 : (Additive.ofMul a : V) ≠ 0 := fun h =>
        ha (Additive.ofMul.injective (by simpa using h))
      have hb0 : (Additive.ofMul b : V) ≠ 0 := fun h =>
        hb1 (Additive.ofMul.injective (by simpa using h))
      have hba : (Additive.ofMul b : V) ≠ Additive.ofMul a := fun h =>
        hb2 (Additive.ofMul.injective h)
      let p : Submodule (ZMod 2) V := Submodule.span (ZMod 2) {Additive.ofMul a}
      have ha'p : (Additive.ofMul a : V) ∈ p := Submodule.subset_span (by simp)
      have hbp : (Additive.ofMul b : V) ∉ p := by
        intro h
        rw [Submodule.mem_span_singleton] at h
        obtain ⟨c, hc⟩ := h
        have hc2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
        rcases hc2 c with rfl | rfl
        · rw [zero_smul] at hc; exact hb0 hc.symm
        · rw [one_smul] at hc; exact hba hc.symm
      obtain ⟨g, hg0, hgb⟩ :=
        LinearMap.exists_extend_of_notMem (p := p) (0 : p →ₗ[ZMod 2] ZMod 2) hbp 1
      have hga : g (Additive.ofMul a : V) = 0 := by
        have h := congrArg (fun l => l ⟨Additive.ofMul a, ha'p⟩) hg0
        simpa using h
      let F : V →ₗ[ZMod 2] V := g.smulRight (Additive.ofMul a)
      have hF : ∀ x : V, F (F x) = 0 := by
        intro x
        show (g.smulRight (Additive.ofMul a)) ((g.smulRight (Additive.ofMul a)) x) = 0
        simp only [LinearMap.smulRight_apply, map_smul, hga, mul_zero, zero_smul, smul_zero]
      let ψ : V →ₗ[ZMod 2] V := LinearMap.id + F
      have hψ : Function.Involutive ψ := by
        intro x
        have e1 : ∀ y : V, ψ y = y + F y := fun y => rfl
        rw [e1 (ψ x), e1 x, map_add, hF x, add_zero]
        rw [add_assoc, ← two_nsmul (F x), h2 (F x), add_zero]
      -- Transport ψ to a MulAut of H.
      let ψm : MulAut H :=
        { toFun := fun h => Additive.toMul (ψ (Additive.ofMul h))
          invFun := fun h => Additive.toMul (ψ (Additive.ofMul h))
          left_inv := fun h => by
            show Additive.toMul (ψ (ψ (Additive.ofMul h))) = h
            rw [hψ]
            rfl
          right_inv := fun h => by
            show Additive.toMul (ψ (ψ (Additive.ofMul h))) = h
            rw [hψ]
            rfl
          map_mul' := fun a' b' => by
            show Additive.toMul (ψ (Additive.ofMul (a' * b'))) =
              Additive.toMul (ψ (Additive.ofMul a')) * Additive.toMul (ψ (Additive.ofMul b'))
            rw [show Additive.ofMul (a' * b') = Additive.ofMul a' + Additive.ofMul b' from rfl,
              map_add]
            rfl }
      have hψm_inv : ∀ h : H, ψm (ψm h) = h := by
        intro h
        show Additive.toMul (ψ (ψ (Additive.ofMul h))) = h
        rw [hψ (Additive.ofMul h)]
        rfl
      have hψm2 : ψm * ψm = 1 := by
        ext h
        show ψm (ψm h) = h
        exact hψm_inv h
      have hψm1 : ψm ≠ 1 := by
        intro h
        have hb_eq : ψm b = b := by rw [h]; rfl
        have key : ψm b = b * a := by
          show Additive.toMul (ψ (Additive.ofMul b)) = b * a
          have e1 : ψ (Additive.ofMul b) = Additive.ofMul b + Additive.ofMul a := by
            show Additive.ofMul b + F (Additive.ofMul b) = _
            have hF' : F (Additive.ofMul b) = Additive.ofMul a := by
              show g (Additive.ofMul b) • Additive.ofMul a = Additive.ofMul a
              rw [hgb, one_smul]
            rw [hF']
          rw [e1]
          rfl
        rw [key] at hb_eq
        exact ha (mul_left_cancel (a := b) (by rw [mul_one]; exact hb_eq))
      have he : e ψm = 1 := htors (e ψm) (by rw [← map_mul, hψm2, map_one])
      exact absurd (e.injective (by rw [he, map_one])) hψm1
    · have hb' : ∀ b' : H, b' = 1 ∨ b' = a := by
        intro b'
        rcases not_and_or.mp (not_exists.mp hb b') with h | h
        · exact Or.inl (not_not.mp h)
        · exact Or.inr (not_not.mp h)
      have hfix : ∀ f : MulAut H, ∀ x : H, f x = x := by
        intro f x
        rcases hb' x with h | h
        · rw [h]; simp
        · rw [h]
          rcases hb' (f a) with h1 | h2
          · exact absurd (f.injective (by rw [h1, map_one])) ha
          · exact h2
      have hsub : ∀ f g : MulAut H, f = g := fun f g => by
        ext x
        rw [hfix f x, hfix g x]
      have key : ∀ x y : Multiplicative ℤ, x = y := fun x y =>
        (e.apply_symm_apply x).symm.trans
          ((congrArg e (hsub (e.symm x) (e.symm y))).trans (e.apply_symm_apply y))
      exact absurd (key 1 (Multiplicative.ofAdd 1)) (by decide)
