import OMAStatements.S_mo_259250

open OMA.S_mo_259250
open Filter
open scoped Topology

lemma two_eq_zero : (2 : K) = 0 := by
  have h : ((2:ℕ) : ZMod 2) = 0 := by decide
  show ((2:ℕ) : K) = 0
  rw [← HahnSeries.single_zero_natCast (Γ := ℤ) (R := ZMod 2) 2, h, map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_259250.main := by
  refine ⟨?_, ?_⟩
  · intro x
    have hEv : (fun h : K => ((x+h)^2 - x^2)/h) =ᶠ[𝓝[≠] (0:K)] (fun h => h) := by
      filter_upwards [self_mem_nhdsWithin] with h h0
      have h0' : h ≠ 0 := h0
      have hsq : (x+h)^2 - x^2 = h^2 := by
        rw [add_sq, two_eq_zero]; ring
      rw [hsq, pow_two]
      exact mul_div_cancel_right₀ h h0'
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).congr' hEv.symm
  · intro h
    obtain ⟨U, hUopen, hUne, hU⟩ := h
    obtain ⟨x₀, hx₀⟩ := hUne
    have hUmem : U ∈ 𝓝 x₀ := hUopen.mem_nhds hx₀
    have hW : (fun z : K => x₀ + z) ⁻¹' U ∈ 𝓝 (0 : K) := (continuous_const_add x₀).tendsto 0 (by simpa using hUmem)
    have hvX : Valued.v (HahnSeries.single (1:ℤ) (1 : ZMod 2) : K) = WithZero.exp (-(1 : ℤ)) :=
      LaurentSeries.valuation_single_zpow _ 1
    have hpow := (Valued.tendsto_zero_pow_of_le_exp_neg_one (R := K)
      (x := (HahnSeries.single (1:ℤ) (1 : ZMod 2) : K)) (by rw [hvX])) hW
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (HahnSeries.single (1:ℤ) (1 : ZMod 2) : K) ^ n ∈ (fun z : K => x₀ + z) ⁻¹' U := Filter.Eventually.exists hpow
    have hXn : (HahnSeries.single (1:ℤ) (1 : ZMod 2) : K) ^ n ≠ 0 :=
      pow_ne_zero _ (HahnSeries.single_ne_zero (by decide))
    have hy : x₀ + (HahnSeries.single (1:ℤ) (1 : ZMod 2) : K) ^ n ∈ U := hn
    have hsq : (x₀ + (HahnSeries.single (1:ℤ) (1 : ZMod 2) : K) ^ n) ^ 2 ≠ x₀ ^ 2 := by
      intro hc
      have h1 : (x₀ + (HahnSeries.single (1:ℤ) (1 : ZMod 2) : K) ^ n) ^ 2 =
          x₀ ^ 2 + ((HahnSeries.single (1:ℤ) (1 : ZMod 2) : K) ^ n) ^ 2 := by
        rw [add_sq, two_eq_zero]; ring
      rw [h1] at hc
      have h2 : ((HahnSeries.single (1:ℤ) (1 : ZMod 2) : K) ^ n) ^ 2 = 0 := by linear_combination hc
      exact pow_ne_zero _ hXn h2
    exact hsq (hU x₀ hx₀ _ hy).symm
