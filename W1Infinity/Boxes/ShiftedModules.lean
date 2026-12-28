module

public import W1Infinity.Boxes.PlanePartitionModules
public import W1Infinity.VertexAlgebra.Closure
public import W1Infinity.Yangian.SpectralShift

import W1Infinity.Boxes.BosonStep

/-!
# Shifted modules

Let `h` be a current of an even vertex algebra `V` whose zero mode vanishes on `V` and whose positive modes are locally
nilpotent on `V`. Every module over `V` can be shifted by `h` (`VertexModule.shift`). The modes of the shifted module
are `a₍ₙ₎' = ∑_k (Δ_k a)₍ₙ₋ₖ₎` with the coefficients of the operator `Δ(z) = exp(∑_{n ≥ 1} ((-1)^{n+1}/n) h₍ₙ₎ z⁻ⁿ)`.
This file contains general statements on shifted modules.

* `ModuleShift.map_shiftCoeff`: **the shift is functorial.** A homomorphism `f` of vertex algebras maps `Δ_k a`, formed
  with `h`, to `Δ_k f(a)`, formed with `f(h)`. The reason is that the operators `Δ_k` are determined by the recursion
  `k Δ_k = ∑_{i+j=k} (-1)^{i+1} Δ_j h₍ᵢ₎`.
* `VertexModule.act_eq_of_vertexClosure`: two structures of a module over `V` on the same space are equal, if the modes
  of the elements of a generating set of `V` agree.
* `IsTightModule.shift`: **irreducible modules of plane partitions and the spectral shift.** Let `U` be an irreducible
  module of `W_{1+∞}` with a lowest vector for the legs `Λ`, where the box `N` is tight. Suppose that the function of
  other legs `Λ'` is obtained from the function of `Λ` by the shift `u ↦ u - c`, and that `N` is tight for `Λ'`. Then
  the module `U`, shifted by the current `cJ`, is an irreducible module with a lowest vector for the legs `Λ'`. The
  reason is that the shift by `cJ` corresponds to a shift of the spectral parameter of the affine Yangian. It does not
  change the submodules, and it changes the eigenvalues `ψ(u)` to `ψ(u - c)`. The corresponding statement for lowest
  vectors is `IsLowestVector.shift`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra W1Inf
open W1Infinity.Algebra hiding invFact
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)

/-! ### The shift is functorial -/

section Functorial

variable {R V W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] [AddCommGroup W]
  [Module R W] [VertexAlgebra R W]

/-- **Homomorphisms are compatible with the operators `Δ_k`**: if `h` and `f(h)` are currents whose zero modes vanish,
then `f(Δ_k a) = Δ_k f(a)`. The operators `Δ_k` are formed with `h` on the left side and with `f(h)` on the right side.
-/
theorem ModuleShift.map_shiftCoeff (f : VertexAlgHom R V W) {h : V} {κ κ' : R} (hh : IsCurrent (R := R) h κ)
    (h0 : ∀ x : V, prod (𝕜 := R) 0 h x = 0) (hh' : IsCurrent (R := R) (f h) κ')
    (h0' : ∀ x : W, prod (𝕜 := R) 0 (f h) x = 0) (k : ℕ) (a : V) :
    f (shiftCoeff (R := R) h k a) = shiftCoeff (R := R) (f h) k (f a) := by
  induction k using Nat.strong_induction_on generalizing a with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [ModuleShift.shiftCoeff_zero, ModuleShift.shiftCoeff_zero]
      rfl
    refine (isUnit_natCast_of_pos (R := R) hk).smul_left_cancel.mp ?_
    rw [← map_smul, ModuleShift.smul_shiftCoeff hh h0, ModuleShift.smul_shiftCoeff hh' h0', map_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have h1 := mem_antidiagonal.mp hy
    obtain ⟨i, j⟩ := y
    rcases i with _ | i
    · rw [Nat.cast_zero, h0, h0', map_zero, map_zero, smul_zero, smul_zero, map_zero]
    · rw [map_smul, ih j (by simp only at h1; omega), VertexAlgHom.map_prod]

end Functorial

/-! ### Modules and generators -/

/-- **A module structure is determined by the modes of generators.** Let `S` and `S'` be two structures of a module over
the even vertex algebra `V` on the same space, and let the set `s` generate `V`. If the modes of the elements of `s`
agree, then all modes agree. -/
theorem VertexModule.act_eq_of_vertexClosure {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
    [VertexAlgebra R V] [AddCommGroup M] [Module R M] {S S' : VertexModule R V M} {s : Set V}
    (hs : vertexClosure R s = ⊤) (h : ∀ x ∈ s, ∀ (n : ℤ) v, S.act n x v = S'.act n x v) (n : ℤ) (x : V) (v : M) :
    S.act n x v = S'.act n x v := by
  let N : Submodule R V :=
    { carrier := {x | ∀ (n : ℤ) v, S.act n x v = S'.act n x v}
      add_mem' := fun hx hy n v => by
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx n v, hy n v]
      zero_mem' := fun n v => by rw [map_zero, map_zero]
      smul_mem' := fun c x hx n v => by rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hx n v] }
  have hN : vertexClosure R s ≤ N := by
    refine vertexClosure_le ⟨fun n v => ?_, h, fun m x y hx hy n v => ?_⟩
    · by_cases hn : n = -1
      · rw [hn, S.vac_neg_one, S'.vac_neg_one]
      · rw [S.vac_ne n v hn, S'.vac_ne n v hn]
    · refine (@VertexModule.iterate_formula R V M _ _ _ _ _ _ _ S x y v m n).trans
        (Eq.trans ?_ (@VertexModule.iterate_formula R V M _ _ _ _ _ _ _ S' x y v m n).symm)
      refine finiteSum_congr fun j => ?_
      rw [hx, hy, hx, hy]
  exact hN (hs ▸ Submodule.mem_top) n v

/-! ### The spectral shift of modules of plane partitions -/

section Tight

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} {Λ Λ' : Fin 3 → YoungDiagram} {N : Box} {U : Type*}
  [AddCommGroup U] [Module K U] [VertexModule K (W1Inf K ε₁ ε₂ ψ) U]

/-- **Lowest vectors and the spectral shift.** If the function of the legs `Λ'` is the function of the legs `Λ`, shifted
by `c`, then a lowest vector for `Λ` is a lowest vector for `Λ'` in the module shifted by the current `cJ`. -/
theorem IsLowestVector.shift {v : U} (hv : IsLowestVector ε₁ ε₂ ψ Λ v) {c : K}
    (hc : legsSeq ε₁ ε₂ ψ Λ' = Yangian.shiftSeq c (legsSeq ε₁ ε₂ ψ Λ)) :
    letI := shiftModule ε₁ ε₂ ψ U c; IsLowestVector ε₁ ε₂ ψ Λ' v := by
  have h1 : ∀ j, (letI := shiftModule ε₁ ε₂ ψ U c; yangianF ε₁ ε₂ ψ U j) v = 0 := fun j => by
    rw [shift_yangianF, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [LinearMap.smul_apply, hv.yangianF_apply, smul_zero]
  have h2 : ∀ n, (letI := shiftModule ε₁ ε₂ ψ U c; yangianPsi ε₁ ε₂ ψ U n) v = legsSeq ε₁ ε₂ ψ Λ' n • v := fun n => by
    rw [shift_yangianPsi_apply ε₁ ε₂ ψ c hv.yangianPsi_apply, hc, Yangian.shiftSeq]
    rfl
  exact @IsLowestVector.of_yangianPsi K _ _ ε₁ ε₂ ψ Λ' U _ _ (shiftModule ε₁ ε₂ ψ U c) v hv.1 h1 h2

/-- **Irreducible modules for tight boxes and the spectral shift.** Let `U` be an irreducible module with a lowest
vector for the legs `Λ`, where the box `N` is tight. If the function of the legs `Λ'` is the function of the legs `Λ`,
shifted by `c`, and if `N` is tight for `Λ'`, then the module shifted by the current `cJ` is an irreducible module with
a lowest vector for the legs `Λ'`. -/
theorem IsTightModule.shift (hU : IsTightModule ε₁ ε₂ ψ Λ N U) {c : K} (hN : IsTight Λ' N)
    (hc : legsSeq ε₁ ε₂ ψ Λ' = Yangian.shiftSeq c (legsSeq ε₁ ε₂ ψ Λ)) :
    letI := shiftModule ε₁ ε₂ ψ U c; IsTightModule ε₁ ε₂ ψ Λ' N U := by
  have h1 := isIrreducible_shift hU.isIrreducible c
  obtain ⟨v, hv⟩ := hU.hasLowest
  have h2 := hv.shift hc
  have h3 := hU.level
  let := shiftModule ε₁ ε₂ ψ U c
  exact ⟨h3, hN, h1, v, h2⟩

end Tight

end W1Infinity
