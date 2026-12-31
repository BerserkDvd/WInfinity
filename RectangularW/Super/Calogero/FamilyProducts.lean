module

public import RectangularW.Calogero.OperatorProducts
public import RectangularW.Super.Calogero.CalogeroCorrelators

import VertexAlgebraTools.DifferentialOperators.MatrixComposition

/-!
# Correlators of products of matrices of operators, for even and odd indices

Let `M(x) = ∑ₛ tₛ(x) (-e∂)^{λ-s}` and `M'(x) = ∑ₛ t'ₛ(x) (-e∂)^{μ-s}` be matrices of operators whose coefficients are
fields of two vertex superalgebras `V` and `W`, where the entries `(a, b)` have the parity `|a| + |b|`. The coefficients
of the product `M(x) M'(x)` are fields of `V ⊗ W` (`familyProduct`). The product contains no signs.

* `HasSpinCalogeroCorrelators.tensor`: **products of operators with spin Calogero correlators have spin Calogero
  correlators**, with the sum of the exponents, for the functional `v ⊗ w ↦ ω(v) ω'(w)`.

*Proof.* As for even indices (`RectangularW.Calogero.FamilyProducts`). The matrices of the correlators contain the sign
for the order of the points (`famCor`). With this sign the correlator of the products is the composition of the two
correlators (`cor_operatorComposition_of_homogeneous`): the sign that arises when the fields of `W` pass those of `V` is
the one in the rule for products of signed matrices (`orderSign_mul_orderSign`).
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra Calogero Ser
open PsiDS
open scoped TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I]

variable {V W κ : Type*} [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] [AddCommGroup W] [Module R W]
  [VertexSuperAlgebra R W] {p : I → Parity} {ω : V →ₗ[R] R} {ω' : W →ₗ[R] R}

/-- **Products of fields with spin Calogero correlators**, for all parities of the matrix indices. Let the operators
`Mⱼ` in `V` and `M'ⱼ` in `W` have spin Calogero correlators with the same kinds and masses and with the exponents `λⱼ`
and `μⱼ`, and let the entries `(a, b)` of their coefficients have the parity `|a| + |b|`. Then the products
`Mⱼ(x) M'ⱼ(x)` in `V ⊗ W` have spin Calogero correlators with the exponents `λⱼ + μⱼ`, for the functional
`v ⊗ w ↦ ω(v) ω'(w)`. -/
theorem HasSpinCalogeroCorrelators.tensor {ε : R} {kind : κ → Bool} {e : κ → Rˣ} {lam mu : κ → R}
    {t : κ → ℕ → I → I → V} {t' : κ → ℕ → I → I → W} (h : HasSpinCalogeroCorrelators p ω ε kind e lam t)
    (h' : HasSpinCalogeroCorrelators p ω' ε kind e mu t')
    (ht : ∀ j s a b, proj (𝕜 := R) (p a + p b) (t j s a b) = t j s a b)
    (ht' : ∀ j s a b, proj (𝕜 := R) (p a + p b) (t' j s a b) = t' j s a b) {Ω : V ⊗[R] W →ₗ[R] R}
    (hΩ : ∀ v w, Ω (v ⊗ₜ w) = ω v * ω' w) :
    HasSpinCalogeroCorrelators p Ω ε kind e (lam + mu) fun j => familyProduct (e j : R) (lam j) (t j) (t' j) :=
      fun n j => by
  obtain ⟨F, hF, hN, hC⟩ := h n j
  obtain ⟨F', hF', hN', hC'⟩ := h' n j
  let E (i : Fin n) : Rˣ := e (j i)
  let L (i : Fin n) : R := lam (j i)
  let A := familyOperator E F
  let B := familyOperator E F'
  let C := A * B.map (tauVec L)
  have hCN : IsNormalizedMatrix C := hN.comp hN' L
  let F'' (s : Fin n → ℕ) : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) := fun x y =>
    (∏ i, ((-E i : Rˣ) : R) ^ s i) • coeffFam (C x y) s
  have h1 : familyOperator E F'' = C := Matrix.ext fun x y =>
    (nonPos_ofFam _).ext (hCN.nonPos x y) fun s => by
      rw [coeffFam_ofFam, smul_smul, invPow, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun i _ => by
        rw [← mul_pow, Units.inv_mul, one_pow], one_smul]
  refine ⟨F'', fun s x y => ?_, ?_, ?_⟩
  · -- the coefficients of the composition
    have hA (z : Fin n → I) (r : Fin n → ℕ) : expand R n (coeffFam (A x z) r) = const R n (elementSign p R x z) *
        cor ω (fun i => (((-E i)⁻¹ : Rˣ) : R) ^ r i • t (j i) (r i) (x i) (z i)) (vac (𝕜 := R)) := by
      rw [cor_smul_all, mul_left_comm]
      change expand R n (coeffFam (ofFam fun s => invPow (fun i => -E i) s • F s x z) r) = _
      rw [coeffFam_ofFam, expand_smul, hF]
      rfl
    have hB (z : Fin n → I) (r : Fin n → ℕ) : expand R n (coeffFam (B z y) r) = const R n (elementSign p R z y) *
        cor ω' (fun i => (((-E i)⁻¹ : Rˣ) : R) ^ r i • t' (j i) (r i) (z i) (y i)) (vac (𝕜 := R)) := by
      rw [cor_smul_all, mul_left_comm]
      change expand R n (coeffFam (ofFam fun s => invPow (fun i => -E i) s • F' s z y) r) = _
      rw [coeffFam_ofFam, expand_smul, hF']
      rfl
    have hS : coeffFam (C x y) s = ∑ z, coeffFam (A x z * tauVec L (B z y)) s := coeffMono_sum _ _ _
    have hU (z : Fin n → I) (i : Fin n) (r : ℕ) : proj (𝕜 := R) (p (x i) + p (z i))
        ((((-E i)⁻¹ : Rˣ) : R) ^ r • t (j i) r (x i) (z i)) = (((-E i)⁻¹ : Rˣ) : R) ^ r • t (j i) r (x i) (z i) := by
      rw [map_smul, ht]
    have hU' (z : Fin n → I) (i : Fin n) (r : ℕ) : proj (𝕜 := R) (p (z i) + p (y i))
        ((((-E i)⁻¹ : Rˣ) : R) ^ r • t' (j i) r (z i) (y i)) = (((-E i)⁻¹ : Rˣ) : R) ^ r • t' (j i) r (z i) (y i) := by
      rw [map_smul, ht']
    rw [famCor]
    simp only [familyProduct_eq]
    rw [cor_smul_all, cor_sum_all, Fintype.piFinset_univ, expand_smul, hS, map_sum, mul_left_comm]
    refine congrArg (const R n (∏ i, ((-E i : Rˣ) : R) ^ s i) * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact cor_operatorComposition_of_homogeneous hΩ (α := p ∘ x) (β := p ∘ z) (γ := p ∘ y)
      (U := fun i r => (((-E i)⁻¹ : Rˣ) : R) ^ r • t (j i) r (x i) (z i))
      (U' := fun i r => (((-E i)⁻¹ : Rˣ) : R) ^ r • t' (j i) r (z i) (y i))
      (hU z) (hU' z) (hN.nonPos x z) (hN'.nonPos z y) (hA z) (hB z) L s
  · exact (congrArg IsNormalizedMatrix h1).mpr hCN
  · exact (congrArg (MatrixCommutesWith _ _) h1).mpr (hC.comp hC')

end RectangularW.Super
