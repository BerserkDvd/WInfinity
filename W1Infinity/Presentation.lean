module

public import W1Infinity.Weights
public import W1Infinity.VertexAlgebra.Graph

/-!
# The universal property of `W1Inf`

`W1Inf R ε₁ ε₂ ψ` is presented by the singular products of its generators: a family `v : ℕ → V` in
a vertex algebra over `R` that satisfies the same formulas (`W1Inf.SatisfiesOPE`) extends uniquely
to a homomorphism `W1Inf.lift` with `gen s ↦ v s`.

A homomorphism that is semilinear over a change of parameters therefore descends to the algebra
with the new parameters (`W1Inf.liftOfSemilinear`). Constructions over the universal parameters
`ℚ[ε₁, ε₂, ψ]` extend in this way to every base ring.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

namespace W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R}
  {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V]

variable (ε₁ ε₂ ψ) in
/-- The family `v` satisfies the singular operator products of the generators of `W1Inf`. -/
def SatisfiesOPE (v : ℕ → V) : Prop :=
  ∀ (s t n : ℕ), prod (𝕜 := R) (n : ℤ) (v s) (v t) =
    (prod (𝕜 := R) (n : ℤ) (gen ε₁ ε₂ ψ s) (gen ε₁ ε₂ ψ t)).coeff.sum
      fun m c => c • derivWord R v (wMonList m)

theorem SatisfiesOPE.poleBound {v : ℕ → V} (h : SatisfiesOPE ε₁ ε₂ ψ v) :
    PoleBound R (fun s => (gen ε₁ ε₂ ψ s, v s)) (fun s => s + 1) := by
  refine ⟨fun s => Nat.succ_pos s, fun s t n => ?_⟩
  have h1 : prod (𝕜 := R) (n : ℤ) (gen ε₁ ε₂ ψ s, v s) (gen ε₁ ε₂ ψ t, v t) =
      ∑ m ∈ (prod (𝕜 := R) (n : ℤ) (gen ε₁ ε₂ ψ s) (gen ε₁ ε₂ ψ t)).coeff.support,
        (prod (𝕜 := R) (n : ℤ) (gen ε₁ ε₂ ψ s) (gen ε₁ ε₂ ψ t)).coeff m •
          derivWord R (fun s => (gen ε₁ ε₂ ψ s, v s)) (wMonList m) := by
    rw [prod_pair]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      refine (eq_sum_basis _).trans (Finset.sum_congr rfl fun m _ => ?_)
      rw [derivWord_pair, basis_eq_derivWord]; rfl
    · rw [Prod.snd_sum]
      refine (h s t n).trans (Finset.sum_congr rfl fun m _ => ?_)
      rw [derivWord_pair]; rfl
  rw [h1]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (derivWord_mem ?_)
  have h2 := prod_mem_wt (gen_mem_wt (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) s) (gen_mem_wt t)
    (n : ℤ) m (Finsupp.mem_support_iff.mp hm)
  have h3 := listDeg_wMonList m
  omega

theorem exists_perm_wMonList (l : List (ℕ × ℕ)) : ∃ m, (wMonList m).Perm l :=
  ⟨monOfList l, wMonList_monOfList l⟩

/-- **Universal property.** A family with the operator products of the generators defines a
homomorphism. -/
def lift (v : ℕ → V) (h : SatisfiesOPE ε₁ ε₂ ψ v) : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) V :=
  homOfPoles basis wMonList basis_eq_derivWord exists_perm_wMonList h.poleBound

@[simp] theorem lift_gen (v : ℕ → V) (h : SatisfiesOPE ε₁ ε₂ ψ v) (s : ℕ) :
    lift v h (gen ε₁ ε₂ ψ s) = v s :=
  homOfPoles_gen basis wMonList basis_eq_derivWord exists_perm_wMonList h.poleBound s

/-- The images of the generators under a homomorphism satisfy the operator products, also after a
change of parameters. -/
theorem satisfiesOPE_of_semilinear {R₀ : Type*} [CommRing R₀] [Algebra ℚ R₀] {η₁ η₂ χ : R₀}
    {σ : R₀ →+* R} (h₁ : σ η₁ = ε₁) (h₂ : σ η₂ = ε₂) (h₃ : σ χ = ψ)
    {φ : W1Inf R₀ η₁ η₂ χ →ₛₗ[σ] V} (hφ : IsVertexHom φ) :
    SatisfiesOPE ε₁ ε₂ ψ fun s => φ (gen η₁ η₂ χ s) := by
  intro s t n
  rw [← hφ.map_prod, ← map_gen σ h₁ h₂ h₃, ← map_gen σ h₁ h₂ h₃,
    ← (map_isVertexHom σ h₁ h₂ h₃).map_prod]
  generalize prod (𝕜 := R₀) (n : ℤ) (gen η₁ η₂ χ s) (gen η₁ η₂ χ t) = x
  have h : (map σ h₁ h₂ h₃ x).coeff = x.coeff.mapRange σ (map_zero σ) := rfl
  rw [h, Finsupp.sum_mapRange_index fun m => by rw [zero_smul]]
  conv_lhs => rw [eq_sum_basis x, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smulₛₗ, basis_eq_derivWord, hφ.map_derivWord]

/-- A homomorphism that is semilinear over a change of parameters descends. -/
def liftOfSemilinear {R₀ : Type*} [CommRing R₀] [Algebra ℚ R₀] {η₁ η₂ χ : R₀}
    {σ : R₀ →+* R} (h₁ : σ η₁ = ε₁) (h₂ : σ η₂ = ε₂) (h₃ : σ χ = ψ)
    (φ : W1Inf R₀ η₁ η₂ χ →ₛₗ[σ] V) (hφ : IsVertexHom φ) :
    VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) V :=
  lift _ (satisfiesOPE_of_semilinear h₁ h₂ h₃ hφ)

theorem liftOfSemilinear_gen {R₀ : Type*} [CommRing R₀] [Algebra ℚ R₀] {η₁ η₂ χ : R₀}
    {σ : R₀ →+* R} (h₁ : σ η₁ = ε₁) (h₂ : σ η₂ = ε₂) (h₃ : σ χ = ψ)
    (φ : W1Inf R₀ η₁ η₂ χ →ₛₗ[σ] V) (hφ : IsVertexHom φ) (s : ℕ) :
    liftOfSemilinear h₁ h₂ h₃ φ hφ (gen ε₁ ε₂ ψ s) = φ (gen η₁ η₂ χ s) := lift_gen _ _ _

end W1Inf

end W1Infinity
