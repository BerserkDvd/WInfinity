module

public import W1Infinity.Degenerate.Insertions

/-!
# Products of any number of insertions

Let `O₀, …, O_{n-1}` be insertions, `Oᵢ : M_{i+1} → M_i`. Their product `O₀(x₀)⋯O_{n-1}(x_{n-1})` is expanded in the
region `|x₀| > ⋯ > |x_{n-1}|`. Its integral against a product `f₀(x₀)⋯f_{n-1}(x_{n-1})` of test functions is the
composition of the operators `Oᵢ fᵢ` (`chainOp`). The lines can be of any kinds and of any of the three sorts: they
cross the surface, end on it from the left, or end on it from the right.

`IsInsertion.family` says that this product is an insertion for the data `LineData.family`: the actions and the kinetic
terms are the sums over the points, and the potential is the sum over the pairs `i < j` of

`-2σ₃ (leftᵢ (-m-2) leftⱼ m - rightᵢ (-m-2) rightⱼ m)`,

the coefficients of the two potentials of the Calogero Hamiltonians. For tuples of test functions the commutators are
`current_chainOp` and `energy_chainOp`, and the equation `H_L G = G H_R` for the correlators is `correlator_chainOp`.

The junction of several lines on one surface is (2.39)–(2.40) of Gaiotto and Rapčák, arXiv:2012.04118.

*Proof.* Induction on `n` with `IsInsertion.comp`. The test functions of `LineData.family` are the formal linear
combinations of tuples `(f₀, …, f_{n-1})`, see `VertexAlgebraTools.Modules.InsertionProducts`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf

universe u v

section Data

variable {R : Type*} [CommRing R] {n : ℕ} {P : Fin n → Type v} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]

/-- **The data of a product** of `n` insertions, in the region `|x₀| > ⋯ > |x_{n-1}|`. -/
def LineData.family (σ : R) (d : ∀ i, LineData R (P i)) : LineData R ((∀ i, P i) →₀ R) where
  left n := onePoint fun i => (d i).left n
  right n := onePoint fun i => (d i).right n
  kinetic := onePoint fun i => (d i).kinetic
  potential m := onePoint (fun i => (d i).potential m) -
    (2 * σ) • (twoPoint (fun i => (d i).left (-(m : ℤ) - 2)) (fun i => (d i).left m) -
      twoPoint (fun i => (d i).right (-(m : ℤ) - 2)) (fun i => (d i).right m))

end Data

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R}

/-- **Products of `n` insertions are insertions**, for lines of any kinds that cross the surface or end on it. -/
theorem IsInsertion.family : {n : ℕ} → {P : Fin n → Type v} → [∀ i, AddCommGroup (P i)] → [∀ i, Module R (P i)] →
    {M : Fin (n + 1) → Type u} → [∀ i, AddCommGroup (M i)] → [∀ i, Module R (M i)] →
    [∀ i, VertexModule R (W1Inf R ε₁ ε₂ ψ) (M i)] → {d : ∀ i, LineData R (P i)} →
    {O : ∀ i : Fin n, P i →ₗ[R] M i.succ →ₗ[R] M i.castSucc} → (∀ i, IsInsertion ε₁ ε₂ ψ (d i) (O i)) →
    IsInsertion ε₁ ε₂ ψ (LineData.family (sigma₃ ε₁ ε₂) d) (onTuples (chainOp n O))
  | 0, P, _, _, M, _, _, _, d, O, h => by
    have e : ∀ x : (∀ i, P i) →₀ R, onTuples (chainOp 0 O) x =
        (Finsupp.linearCombination R (fun _ => (1 : R)) x) • LinearMap.id := fun x => by
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun f _ => by rw [smul_assoc, one_smul]; rfl
    have z : ∀ A : ∀ i, Module.End R (P i), onePoint A = 0 := fun A => by
      ext f; simp [onePoint]
    have z' : ∀ A B : ∀ i, Module.End R (P i), twoPoint A B = 0 := fun A B => by
      ext f; simp [twoPoint]
    constructor
    · intro n f v
      simp [LineData.family, z, e]
    · intro f v
      simp [LineData.family, z, z', e]
  | n + 1, P, _, _, M, _, _, _, d, O, h => by
    have ih := IsInsertion.family (M := fun i => M i.succ) fun i => h i.succ
    have hc := ((h 0).comp ih).comap (d' := LineData.family (sigma₃ ε₁ ε₂) d) splitFirst
      (fun n g => splitFirst_onePoint _ g) (fun n g => splitFirst_onePoint _ g) (fun g => splitFirst_onePoint _ g)
      fun m g => by
        simp only [LineData.family, LineData.prod, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
          splitFirst_onePoint, splitFirst_twoPoint, LinearMap.add_apply, LinearMap.lTensor_sub, LinearMap.lTensor_smul]
        module
    rw [← onTuples_comp] at hc
    exact hc

end W1Infinity.Degenerate
