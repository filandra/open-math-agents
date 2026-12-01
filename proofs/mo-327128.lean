import OMAStatements.S_mo_327128

open Matrix OMA.S_mo_327128

namespace C327128

/-- The standard symplectic form on ℂ². -/
noncomputable def om : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => x 0 * y 1 - x 1 * y 0)
    (by intro x z y; simp [Pi.add_apply]; ring)
    (by intro c x y; simp [Pi.smul_apply, smul_eq_mul]; ring)
    (by intro x y z; simp [Pi.add_apply]; ring)
    (by intro c x y; simp [Pi.smul_apply, smul_eq_mul]; ring)

/-- The trivial representation. -/
def rho : Matrix.SpecialLinearGroup (Fin 2) ℂ →* ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) where
  toFun _ := LinearEquiv.refl ℂ _
  map_one' := rfl
  map_mul' _ _ := rfl

def e0 : Fin 2 → ℂ := ![1, 0]

def F : ℤ → Submodule ℂ (Fin 2 → ℂ) :=
  fun i => if i = -1 then ⊤ else if i = 0 then Submodule.span ℂ {e0} else ⊥

end C327128

open C327128

theorem OMA.solution : type_of% @OMA.S_mo_327128.main := by
  intro h
  have h1 : ∀ x y : Fin 2 → ℂ, om x y = -(om y x) := by
    intro x y
    simp [om]
    ring
  have h2 : ∀ x : Fin 2 → ℂ, (∀ y, om x y = 0) → x = 0 := by
    intro x hx
    have hx0 : x 0 = 0 := by have hh := hx ![0, 1]; simpa [om] using hh
    have hx1 : x 1 = 0 := by have hh := hx ![1, 0]; simpa [om] using hh
    funext i
    fin_cases i <;> simp [hx0, hx1]
  have h3 : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (x y : Fin 2 → ℂ),
      om (rho g x) (rho g y) = om x y := by
    intro g x y
    rfl
  have h4 : ∀ (v : Fin 2 → ℂ) (l : (Fin 2 → ℂ) →ₗ[ℂ] ℂ),
      ∃ P : MvPolynomial (Fin 2 × Fin 2) ℂ,
        ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
          l (rho g v) = MvPolynomial.eval (fun ij : Fin 2 × Fin 2 => g.1 ij.1 ij.2) P := by
    intro v l
    refine ⟨MvPolynomial.C (l v), fun g => ?_⟩
    show l v = MvPolynomial.eval (fun ij : Fin 2 × Fin 2 => g.1 ij.1 ij.2) (MvPolynomial.C (l v))
    exact (MvPolynomial.eval_C _).symm
  have h5 : ∀ (v : Fin 2 → ℂ) (l : (Fin 2 → ℂ) →ₗ[ℂ] ℂ),
      HasDerivAt (fun t : ℂ => l (rho (upperRoot t) v))
          (l ((0 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) v)) 0 ∧
      HasDerivAt (fun t : ℂ => l (rho (lowerRoot t) v))
          (l ((0 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) v)) 0 := by
    intro v l
    have hl0 : l ((0 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) v) = 0 := by simp
    constructor
    · rw [hl0]
      show HasDerivAt (fun _ : ℂ => l v) 0 0
      exact hasDerivAt_const 0 (l v)
    · rw [hl0]
      show HasDerivAt (fun _ : ℂ => l v) 0 0
      exact hasDerivAt_const 0 (l v)
  have h6a : F (-(1 : ℤ)) = ⊤ := by simp [F]
  have h6b : F (1 : ℤ) = ⊥ := by simp [F]
  have h7 : ∀ i : ℤ, -(1 : ℤ) ≤ i → i < (1 : ℤ) → F (i + 1) ≤ F i := by
    intro i hi1 hi2
    interval_cases i
    · have h01 : (-1 : ℤ) + 1 = 0 := by norm_num
      rw [h01, h6a]
      exact le_top
    · have h01 : (0 : ℤ) + 1 = 1 := by norm_num
      rw [h01, h6b]
      exact bot_le
  have h8 : ∀ i : ℤ, -(1 : ℤ) ≤ i → i ≤ (1 : ℤ) →
      ∀ v : Fin 2 → ℂ, v ∈ F (-i) ↔ ∀ w ∈ F i, om w v = 0 := by
    intro i hi1 hi2 v
    interval_cases i
    · -- i = -1
      have hn : -(-1 : ℤ) = 1 := by norm_num
      rw [hn, h6b, h6a]
      constructor
      · intro hv w _
        have hv0 : v = 0 := (Submodule.mem_bot ℂ).mp hv
        rw [hv0]
        simp
      · intro hw
        rw [Submodule.mem_bot]
        apply h2 v
        intro y
        have hwy := hw y Submodule.mem_top
        rw [h1 y v, neg_eq_zero] at hwy
        exact hwy
    · -- i = 0
      have hn0 : -(0 : ℤ) = 0 := by norm_num
      have hF0 : F (0 : ℤ) = Submodule.span ℂ {e0} := by simp [F]
      rw [hn0, hF0]
      have hom_e0 : om e0 v = v 1 := by simp [om, e0]
      constructor
      · intro hv w hw
        obtain ⟨c, hc⟩ := (Submodule.mem_span_singleton).mp hw
        obtain ⟨d, hd⟩ := (Submodule.mem_span_singleton).mp hv
        have h0 : om e0 v = 0 := by rw [← hd]; simp [om, e0]
        rw [← hc, map_smul, LinearMap.smul_apply, h0, smul_zero]
      · intro hw
        have h0 : om e0 v = 0 := hw e0 (Submodule.mem_span_singleton_self _)
        rw [hom_e0] at h0
        refine (Submodule.mem_span_singleton).mpr ⟨v 0, ?_⟩
        funext i
        fin_cases i <;> simp [e0, h0]
    · -- i = 1
      rw [h6a, h6b]
      constructor
      · intro _ w hw
        have hw0 : w = 0 := (Submodule.mem_bot ℂ).mp hw
        rw [hw0]
        simp
      · intro _
        exact Submodule.mem_top
  have h9 : ∀ i : ℤ, -(1 : ℤ) ≤ i → i ≤ (1 : ℤ) →
      ∀ v ∈ F i,
        (0 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) ((0 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) v) -
          (0 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) ((0 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) v) ∈ F i := by
    intro i _ _ v _
    simp
  have h10 : ∀ i : ℤ, -(1 : ℤ) ≤ i → i < (1 : ℤ) →
      ∀ v ∈ F i, (0 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) v ∈ F (i + 1) := by
    intro i _ _ v _
    simp
  have hconc := h (Fin 2 → ℂ) om rho 0 0 1 F h1 h2 h3 h4 h5 h6a h6b h7 h8 h9 h10
  have hb := hconc (-1) (by norm_num) (by norm_num)
  -- simplify the source of the map at i = -1
  have hrl : (rho reflection).toLinearMap = LinearMap.id := rfl
  have hsrc : F (-1) ⊓ (F (-(-1 : ℤ) - 1)).map (rho reflection).toLinearMap =
      Submodule.span ℂ {e0} := by
    rw [hrl, Submodule.map_id]
    simp [F]
  have hmap : ∀ z : ↥(F (-1) ⊓ (F (-(-1 : ℤ) - 1)).map (rho reflection).toLinearMap),
      ((F (-1 + 1)).comap (F (-1)).subtype).mkQ (⟨z.1, z.property.1⟩ : F (-1)) = 0 := by
    intro z
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    simp only [Submodule.subtype_apply]
    show z.1 ∈ F ((0 : ℤ))
    have hz : z.1 ∈ Submodule.span ℂ {e0} := by
      rw [← hsrc]
      exact ⟨z.property.1, z.property.2⟩
    have hF0 : F (0 : ℤ) = Submodule.span ℂ {e0} := by simp [F]
    rw [hF0]
    exact hz
  have hinj := hb.injective
  have he0 : e0 ∈ F (-1) ⊓ (F (-(-1 : ℤ) - 1)).map (rho reflection).toLinearMap := by
    rw [hsrc]
    exact Submodule.mem_span_singleton_self _
  have h0m : (0 : Fin 2 → ℂ) ∈ F (-1) ⊓ (F (-(-1 : ℤ) - 1)).map (rho reflection).toLinearMap := by
    rw [hsrc]
    exact Submodule.zero_mem _
  have hne : (⟨e0, he0⟩ : ↥(F (-1) ⊓ (F (-(-1 : ℤ) - 1)).map (rho reflection).toLinearMap)) ≠
      ⟨0, h0m⟩ := by
    intro hcon
    have hval : e0 = (0 : Fin 2 → ℂ) := congrArg Subtype.val hcon
    have h1e : e0 0 = 1 := by simp [e0]
    rw [hval] at h1e
    simp at h1e
  have himg := hinj ((hmap ⟨e0, he0⟩).trans (hmap ⟨0, h0m⟩).symm)
  exact hne himg
