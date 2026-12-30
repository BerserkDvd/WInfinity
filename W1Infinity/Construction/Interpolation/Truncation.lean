module

public import W1Infinity.Construction.Interpolation.Universal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Surjection to the finite Miura algebra at integer rank

Let `α` be an element of a commutative `ℚ`-algebra `𝕜` and `L` a natural number. If the parameter `λ` of the algebra
`W_{1+∞}` (`UniversalW1InfAt 𝕜 α λ` with the basis `basisVec m`, `W1Infinity.Construction.Interpolation.Universal`) is
equal to `L`, this algebra maps to `L` free bosons of level `α + 1` (the case of rank `L`). Its image is the algebra
`W_L` of the Miura fields of these bosons (`wLSubalgebra α L`, `W1Infinity.Construction.FixedRank`).

* `truncationWInfToBoson α L` is this homomorphism to the algebra of `L` free bosons. It sends the basis vector
  `basisVec m` to the Miura monomial `evalMiuraPBW α L m` (`W1Infinity.Construction.Monomials`).
* `truncationWInf α L` is the same homomorphism with target `W_L`.
* `truncationWInf_surjective`: it is onto.
* `evalMiuraPBW_mem_wLSubalgebra`: the Miura monomials of all `m` lie in `W_L`, also if `m` contains fields of spin
  greater than `L`.

These maps preserve the products because the structure constants of `W_{1+∞}` at `λ = L` describe the products of the
Miura monomials for every `L`, not only for large `L` (`evalMiuraPBW_prod_eq_sum_wInfStructConst_all_L`,
`W1Infinity.Construction.Interpolation.Continuation`). The map is onto because the Miura monomials span `W_L`. No
condition on `α` is needed, and `L = 0` is allowed.

The kernel is not determined here. For the parameters `ε₁, ε₂, ψ`, with `ε₁` and `ε₂` invertible, it is described by
`toFock_eq_zero_iff` in `W1Infinity.Truncation`. Gaiotto, Rapčák and Zhou, arXiv:2309.16929, §4.5, define the
truncations for every matrix rank.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open VertexAlgebraTools

open scoped TensorProduct

section Truncations

variable {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]

/-- **The truncation of `W_{1+∞}` to free bosons** (Gaiotto, Rapčák and Zhou, arXiv:2309.16929, §4.5). If the parameter
`λ` is a natural number `L`, there is a homomorphism of vertex algebras from `W_{1+∞}` to `L` free bosons of level
`α + 1` that takes the basis vector `basisVec m` to the Miura monomial `evalMiuraPBW α L m`, for every monomial `m`.
Here `α` is an element of a commutative `ℚ`-algebra, and `L = 0` is allowed. -/
def truncationWInfToBoson (α : 𝕜) (L : ℕ) :
    VertexAlgHom 𝕜 (UniversalW1InfAt 𝕜 α (L : 𝕜)) (FreeBosons 𝕜 L (α + 1)) :=
  let φ : UniversalW1InfAt 𝕜 α (L : 𝕜) →ₗ[𝕜] FreeBosons 𝕜 L (α + 1) :=
    UniversalW1InfAt.liftLinear fun m => evalMiuraPBW α L m
  have hvac : φ (VertexSuperAlgebra.vac (𝕜 := 𝕜)) = VertexSuperAlgebra.vac (𝕜 := 𝕜) := by
    rw [UniversalW1InfAt.vac_eq, FreeBosons.vac_eq]
    change φ (UniversalW1InfAt.basisVec 0) = FreeBosons.vac
    rw [UniversalW1InfAt.liftLinear_basisVec]
    exact evalMiuraPBW_zero α L
  have hprod : ∀ (n : ℤ) (a b : UniversalW1InfAt 𝕜 α (L : 𝕜)),
      φ (VertexSuperAlgebra.prod (𝕜 := 𝕜) n a b) =
        VertexSuperAlgebra.prod (𝕜 := 𝕜) n (φ a) (φ b) := by
    intro n a b
    rw [UniversalW1InfAt.eq_sum_basisVec a, UniversalW1InfAt.eq_sum_basisVec b,
      map_sum (VertexSuperAlgebra.prod (𝕜 := 𝕜) n), LinearMap.sum_apply, map_sum,
      map_sum φ, map_sum (VertexSuperAlgebra.prod (𝕜 := 𝕜) n), LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [map_smul, LinearMap.smul_apply, map_sum, map_smul, map_sum,
      map_smul, map_smul, LinearMap.smul_apply, map_sum φ, map_sum,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [map_smul, map_smul, map_smul, map_smul]
    congr 1; congr 1
    dsimp only [φ]
    rw [UniversalW1InfAt.liftLinear_basisVec, UniversalW1InfAt.liftLinear_basisVec,
      UniversalW1InfAt.prod_eq, UniversalW1InfAt.prod_basisVec,
      evalMiuraPBW_prod_eq_sum_wInfStructConst_all_L]
    unfold UniversalW1InfAt.prodOnBasis
    by_cases hn : n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ)
    · rw [ite_eq_left hn, ite_eq_left hn, map_sum]
      refine Finset.sum_congr rfl fun m₃ _ => by
        rw [map_smul, UniversalW1InfAt.liftLinear_basisVec]
    · rw [ite_eq_right hn, ite_eq_right hn, map_zero]
  { toLinearMap := φ
    map_proj' := fun p a => by
      cases p <;> simp [VertexAlgebra.proj_even_eq, VertexAlgebra.odd_eq_zero]
    map_vac' := hvac
    map_T' := fun a => by
      rw [← VertexSuperAlgebra.prod_neg_two_vac (𝕜 := 𝕜) a,
        ← VertexSuperAlgebra.prod_neg_two_vac (𝕜 := 𝕜) (φ a), hprod (-2) a _, hvac]
    map_prod' := hprod }

/-- The truncation homomorphism `truncationWInfToBoson α L` takes the basis vector for the monomial `m` to the Miura
monomial of `m` in `L` bosons. -/
@[simp] theorem truncationWInfToBoson_basisVec (α : 𝕜) (L : ℕ) (m : WMonomial) :
    truncationWInfToBoson α L (UniversalW1InfAt.basisVec m) = evalMiuraPBW α L m :=
  UniversalW1InfAt.liftLinear_basisVec _ m

/-- Every Miura monomial of `L` bosons lies in the algebra `W_L` of their Miura fields (`wLSubalgebra α L`), also if it
contains fields of spin greater than `L`. These fields are zero. -/
theorem evalMiuraPBW_mem_wLSubalgebra (α : 𝕜) (L : ℕ) (m : WMonomial) :
    evalMiuraPBW α L m ∈ (wLSubalgebra α L).carrier := by
  have hmiura : ∀ s : ℕ, FreeBosons.miuraU α L (s + 1) ∈ (wLSubalgebra α L).carrier := by
    intro s
    by_cases hs : s + 1 ≤ L
    · have hfilt : inFilt L (Finsupp.single (s, 0) 1) := by
        intro p hp
        have heq := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
        subst heq; exact hs
      have hm := evalMiuraPBW_mem_PBWSpan α L hfilt
      rwa [evalMiuraPBW_single_one, Function.iterate_zero_apply] at hm
    · rw [FreeBosons.miuraU_eq_zero_of_lt α L (s + 1) (by omega)]
      exact Submodule.zero_mem _
  have hT_iter : ∀ (r : ℕ) {v : FreeBosons 𝕜 L (α + 1)},
      v ∈ (wLSubalgebra α L).carrier →
        ((FreeBosons.T (L := L) (κ := α + 1))^[r]) v ∈ (wLSubalgebra α L).carrier := by
    intro r v hv
    induction r with
    | zero => exact hv
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact (wLSubalgebra α L).T_mem' ih
  unfold evalMiuraPBW
  induction (wMonList m) with
  | nil => exact (wLSubalgebra α L).vac_mem'
  | cons p tl ih =>
    simp only [List.foldr_cons]
    exact (wLSubalgebra α L).prod_mem' (-1) (hT_iter p.2 (hmiura p.1)) ih

/-- The truncation homomorphism from `W_{1+∞}` at `λ = L` to the algebra `W_L` of the Miura fields of `L` free bosons of
level `α + 1` (`wLSubalgebra α L`), for every natural number `L` and every element `α` of a commutative `ℚ`-algebra.
It takes the basis vector `basisVec m` to the Miura monomial `evalMiuraPBW α L m`. -/
def truncationWInf (α : 𝕜) (L : ℕ) :
    VertexAlgHom 𝕜 (UniversalW1InfAt 𝕜 α (L : 𝕜)) (wLSubalgebra α L).carrier :=
  let g : WMonomial → (wLSubalgebra α L).carrier := fun m =>
    ⟨evalMiuraPBW α L m, evalMiuraPBW_mem_wLSubalgebra α L m⟩
  let ψ : UniversalW1InfAt 𝕜 α (L : 𝕜) →ₗ[𝕜] (wLSubalgebra α L).carrier :=
    UniversalW1InfAt.liftLinear g
  have hval : ∀ x : UniversalW1InfAt 𝕜 α (L : 𝕜), (ψ x).val = truncationWInfToBoson α L x := by
    intro x
    rw [UniversalW1InfAt.eq_sum_basisVec x, map_sum, map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun m _ => by
      rw [map_smul, map_smul, Submodule.coe_smul_of_tower, truncationWInfToBoson_basisVec]
      dsimp only [ψ]
      rw [UniversalW1InfAt.liftLinear_basisVec g m]
  { toLinearMap := ψ
    map_proj' := fun p a => Subtype.ext (by
      rw [hval]
      change truncationWInfToBoson α L (VertexSuperAlgebra.proj (𝕜 := 𝕜) p a) =
        VertexSuperAlgebra.proj (𝕜 := 𝕜) p (ψ a).val
      rw [hval]
      exact (truncationWInfToBoson α L).map_proj p a)
    map_vac' := Subtype.ext (by
      rw [hval]
      exact (truncationWInfToBoson α L).map_vac)
    map_T' := fun a => Subtype.ext (by
      rw [hval]
      change truncationWInfToBoson α L (VertexSuperAlgebra.T (𝕜 := 𝕜) a) =
        VertexSuperAlgebra.T (𝕜 := 𝕜) (ψ a).val
      rw [hval]
      exact (truncationWInfToBoson α L).map_T a)
    map_prod' := fun n a b => Subtype.ext (by
      rw [hval]
      change truncationWInfToBoson α L (VertexSuperAlgebra.prod (𝕜 := 𝕜) n a b) =
        VertexSuperAlgebra.prod (𝕜 := 𝕜) n (ψ a).val (ψ b).val
      rw [hval, hval]
      exact (truncationWInfToBoson α L).map_prod n a b) }

/-- The truncation homomorphisms with the targets `W_L` (`truncationWInf`) and the whole algebra of `L` free bosons
(`truncationWInfToBoson`) have the same values. -/
@[simp] theorem truncationWInf_val (α : 𝕜) (L : ℕ) (x : UniversalW1InfAt 𝕜 α (L : 𝕜)) :
    (truncationWInf α L x).val = truncationWInfToBoson α L x := by
  let g : WMonomial → (wLSubalgebra α L).carrier := fun m =>
    ⟨evalMiuraPBW α L m, evalMiuraPBW_mem_wLSubalgebra α L m⟩
  rw [UniversalW1InfAt.eq_sum_basisVec x, map_sum, map_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun m _ => by
    rw [map_smul, map_smul, Submodule.coe_smul_of_tower, truncationWInfToBoson_basisVec]
    congr 1
    change (UniversalW1InfAt.liftLinear g
      (UniversalW1InfAt.basisVec (R := 𝕜) (α := α) (lam := (L : 𝕜)) m)).val = _
    rw [UniversalW1InfAt.liftLinear_basisVec g m]

/-- The truncation homomorphism from `W_{1+∞}` at `λ = L` to the algebra `W_L` of the Miura fields of `L` free bosons
(`truncationWInf α L`) is surjective. -/
theorem truncationWInf_surjective (α : 𝕜) (L : ℕ) :
    Function.Surjective (truncationWInf α L) := by
  intro y
  let rep := (wL_pbw_basis α L).repr y
  refine ⟨∑ x ∈ rep.support, rep x • UniversalW1InfAt.basisVec x.1, ?_⟩
  apply Subtype.ext
  rw [truncationWInf_val, map_sum]
  have hy : y = ∑ x ∈ rep.support, rep x • wL_pbw_basis α L x := by
    simpa [rep, Finsupp.linearCombination_apply, Finsupp.sum] using
      ((wL_pbw_basis α L).linearCombination_repr y).symm
  conv_rhs => rw [hy]
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, truncationWInfToBoson_basisVec, Submodule.coe_smul_of_tower, wL_pbw_basis_apply]

end Truncations

end W1Infinity.Fock
