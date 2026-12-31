module

public import RectangularW.Super.Calogero.KindFamilies
public import VertexAlgebraTools.Correlators.Reconstruction
public import VertexAlgebraTools.Conformal.Gradings

import VertexAlgebraTools.Correlators.Rationality

/-!
# Fields whose correlators commute with a spin Calogero Hamiltonian, for even and odd indices

This is the version of `RectangularW.Calogero.CalogeroCorrelators` for matrices whose indices can be even or odd. Let
`V` be a vertex superalgebra with a linear functional `ω`, which defines correlators. For `j` in an index set let
`tⱼ₀, tⱼ₁, …` be matrices of vectors of `V`, with rows and columns in a finite set `I` of even and odd elements. They
define matrices of operators

`Mⱼ(x) = ∑ₛ tⱼₛ(x) (-eⱼ∂)^{λⱼ-s}`,

each with a mass `eⱼ`, an exponent `λⱼ` and one of two kinds. The fields have *spin Calogero correlators*
(`HasSpinCalogeroCorrelators`) if every correlator `⟨M_{j_{n-1}}(x_{n-1}) ⋯ M_{j₀}(x₀)⟩`, formed with the sign for the
order of the points (`famCor`), is a normalized matrix of operators that commutes with the spin Calogero Hamiltonian
`superKindCalogero` for particles of these kinds and masses. It contains the graded exchange of the spins.

* `HasSpinCalogeroCorrelators.sameCorrelators`: **the kinds, the masses and the exponents determine the correlators.**
  The same holds for a single correlator (`IsSpinCalogeroCorrelator.cor_eq`).
* `HasSpinCalogeroCorrelators.of_charge`: if the masses of the two kinds satisfy `μ + ν + (K₁ - K₂)ε = 0`, where `K₁`
  is the number of the even indices and `K₂` the number of the odd ones, it is enough that the correlators commute with
  the operators of first order `Q^{ab}`, `a ≠ b`.
* `hasSpinCalogeroCorrelators_of_isMatrixMiura`: **Miura families of the two kinds have spin Calogero correlators**, if
  `V` has a grading of CFT type and `ω` is the vacuum expectation value.
* `exists_isNormalizedMatrix_of_wt`: in this case the correlators of fields of the weights `0, 1, 2, …` are normalized.

*Proof.* As for even indices: a normalized matrix with given exponents that commutes with the Hamiltonian is unique,
and it determines the correlators. For the third statement see `RectangularW.Super.Calogero.KindFamilies`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra Calogero Ser
open PsiDS

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I]

variable {V : Type*} [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {W : Type*} [AddCommGroup W] [Module R W]
  [VertexSuperAlgebra R W] {κ : Type*}

/-- **A spin Calogero correlator** for the parities `p` of the matrix indices. For every `j ∈ κ` let `tⱼ` be a sequence
of matrices of vectors of a vertex superalgebra. They define the operators `Mⱼ(x) = ∑ₛ tⱼₛ(x) (-eⱼ∂)^{λⱼ-s}` with the
mass `eⱼ` and the exponent `λⱼ`. The kind of `Mⱼ` is `true` or `false`. The condition on a sequence `j₀, …, j_{n-1}` is
that the correlator `⟨M_{j_{n-1}}(x_{n-1}) ⋯ M_{j₀}(x₀)⟩`, formed with the functional `ω` and with the sign for the
order of the points (`famCor`), is the expansion of a normalized matrix of operators that commutes with the spin
Calogero Hamiltonian for particles of these kinds and masses. -/
def IsSpinCalogeroCorrelator (p : I → Parity) (ω : V →ₗ[R] R) (ε : R) (kind : κ → Bool) (e : κ → Rˣ) (lam : κ → R)
    (t : κ → ℕ → I → I → V) {n : ℕ} (j : Fin n → κ) : Prop :=
  ∃ F : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R),
    (∀ s x y, expand R n (F s x y) = famCor p ω (fun i => t (j i)) s x y) ∧
      IsNormalizedMatrix (familyOperator (fun i => e (j i)) F) ∧
        MatrixCommutesWith (superKindCalogero p (fun i => e (j i)) ε fun i => kind (j i)) (fun i => lam (j i))
          (familyOperator (fun i => e (j i)) F)

/-- **Fields with spin Calogero correlators** for the parities `p` of the matrix indices: the correlators
`⟨M_{j_{n-1}}(x_{n-1}) ⋯ M_{j₀}(x₀)⟩` for all `n` and all sequences `j₀, …, j_{n-1}` satisfy the condition
`IsSpinCalogeroCorrelator`. -/
def HasSpinCalogeroCorrelators (p : I → Parity) (ω : V →ₗ[R] R) (ε : R) (kind : κ → Bool) (e : κ → Rˣ) (lam : κ → R)
    (t : κ → ℕ → I → I → V) : Prop :=
  ∀ (n : ℕ) (j : Fin n → κ), IsSpinCalogeroCorrelator p ω ε kind e lam t j

variable {p : I → Parity} {ω : V →ₗ[R] R} {ω' : W →ₗ[R] R} {ε : R} {kind : κ → Bool} {e : κ → Rˣ} {lam : κ → R}
  {t : κ → ℕ → I → I → V} {t' : κ → ℕ → I → I → W}

/-- **The kinds, the masses and the exponents determine every single correlator** that satisfies the condition. -/
theorem IsSpinCalogeroCorrelator.famCor_eq {n : ℕ} {j : Fin n → κ} (h : IsSpinCalogeroCorrelator p ω ε kind e lam t j)
    (h' : IsSpinCalogeroCorrelator p ω' ε kind e lam t' j) :
    famCor p ω (fun i => t (j i)) = famCor p ω' fun i => t' (j i) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  obtain ⟨F', h1', h2', h3'⟩ := h'
  obtain rfl : F = F' := familyOperator_injective (eq_of_superTwoKindCalogero (fun i => (e _).isUnit) h2 h2' h3 h3')
  exact funext fun s => Matrix.ext fun x y => (h1 s x y).symm.trans (h1' s x y)

/-- The correlators of the fields, without the sign for the order of the points. -/
theorem IsSpinCalogeroCorrelator.cor_eq {n : ℕ} {j : Fin n → κ} (h : IsSpinCalogeroCorrelator p ω ε kind e lam t j)
    (h' : IsSpinCalogeroCorrelator p ω' ε kind e lam t' j) (s : Fin n → ℕ) (x y : Fin n → I) :
    cor ω (fun i => t (j i) (s i) (x i) (y i)) (vac (𝕜 := R)) =
      cor ω' (fun i => t' (j i) (s i) (x i) (y i)) (vac (𝕜 := R)) := by
  have h1 := const_elementSign_mul_famCor p ω (fun i => t (j i)) s x y
  rw [h.famCor_eq h', const_elementSign_mul_famCor] at h1
  exact h1.symm

namespace HasSpinCalogeroCorrelators

/-- **The Hamiltonian and the exponents determine the correlators.** Two families of fields, possibly in different
vertex superalgebras, that have spin Calogero correlators with the same data have the same correlators. -/
theorem sameCorrelators (h : HasSpinCalogeroCorrelators p ω ε kind e lam t)
    (h' : HasSpinCalogeroCorrelators p ω' ε kind e lam t') :
    SameCorrelators ω ω' (fun q : κ × ℕ × I × I => t q.1 q.2.1 q.2.2.1 q.2.2.2)
      fun q : κ × ℕ × I × I => t' q.1 q.2.1 q.2.2.1 q.2.2.2 := fun n c =>
  (h n fun i => (c i).1).cor_eq (h' n fun i => (c i).1) (fun i => (c i).2.1) (fun i => (c i).2.2.1)
    fun i => (c i).2.2.2

/-- Homomorphisms that preserve the functionals preserve spin Calogero correlators. -/
theorem map (h : HasSpinCalogeroCorrelators p ω ε kind e lam t) (φ : VertexAlgHom R V W) (hφ : ∀ v, ω' (φ v) = ω v) :
    HasSpinCalogeroCorrelators p ω' ε kind e lam fun j s a b => φ (t j s a b) := fun n j => by
  obtain ⟨F, h1, h2⟩ := h n j
  refine ⟨F, fun s x y => (h1 s x y).trans ?_, h2⟩
  have h3 := cor_hom φ hφ (fun i => t (j i) (s i) (x i) (y i)) (vac (𝕜 := R))
  rw [VertexAlgHom.map_vac] at h3
  rw [famCor, famCor, h3]

/-- A part of the operators also has spin Calogero correlators. -/
theorem comp {κ' : Type*} (h : HasSpinCalogeroCorrelators p ω ε kind e lam t) (g : κ' → κ) :
    HasSpinCalogeroCorrelators p ω ε (kind ∘ g) (e ∘ g) (lam ∘ g) fun j => t (g j) := fun n j => h n fun i => g (j i)

/-- **Operators of first order.** Let the masses of operators of the same kind be equal, and let the masses `μ` and `ν`
of operators of different kinds satisfy `μ + ν + (K₁ - K₂)ε = 0`. It is enough to assume that the correlators are
normalized and commute with the operators of first order `superTwoKindCharge` for `a ≠ b`. -/
theorem of_charge [Nontrivial I] (h₁ : ∀ i j, kind i = kind j → e i = e j)
    (h₂ : ∀ i j, kind i ≠ kind j → (e i : R) + e j + sdim R p * ε = 0)
    (h : ∀ (n : ℕ) (j : Fin n → κ), ∃ F : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R),
      (∀ s x y, expand R n (F s x y) = famCor p ω (fun i => t (j i)) s x y) ∧
        IsNormalizedMatrix (familyOperator (fun i => e (j i)) F) ∧ ∀ a b : I, a ≠ b →
          MatrixCommutesWith (superTwoKindCharge p (fun i => (e (j i) : R)) ε (fun i => kind (j i)) a b)
            (fun i => lam (j i)) (familyOperator (fun i => e (j i)) F)) :
    HasSpinCalogeroCorrelators p ω ε kind e lam t := fun n j => by
  obtain ⟨F, hF, hN, hQ⟩ := h n j
  exact ⟨F, hF, hN, MatrixCommutesWith.superTwoKindCalogero (isTwoKinds_kindCoupling (fun _ _ => h₁ _ _) fun _ _ =>
    h₂ _ _) (fun i => (e (j i)).isUnit) hN hQ⟩

end HasSpinCalogeroCorrelators

/-! ### Vertex superalgebras with a grading -/

section Grading

variable {G : VertexAlgebraTools.WeightGrading R V} (hG : G.CFTType) {ω : V →ₗ[R] R} (hω : ∀ d ≠ 0, ∀ x ∈ G.wt d,
  ω x = 0)
  (hω' : ω (vac (𝕜 := R)) = 1) {t : κ → ℕ → I → I → V} (h0 : ∀ j a b, t j 0 a b = dl R a b • vac (𝕜 := R))
  (ht : ∀ j (s : ℕ) a b, t j s a b ∈ G.wt s)
  (hp : ∀ j s a b, proj (𝕜 := R) (p a + p b) (t j s a b) = t j s a b)
include hG hω hω' h0 ht hp

omit [Fintype I] in
/-- **For fields of the weights `0, 1, 2, …` the correlators are normalized.** Let `V` have a grading of CFT type, let
`ω` be the vacuum expectation value, let `t₀` be the identity matrix, and let the matrix element `(a, b)` of `tₛ` have
the weight `s` and the parity `|a| + |b|`. -/
theorem exists_isNormalizedMatrix_of_wt (e : κ → Rˣ) {n : ℕ} (j : Fin n → κ) :
    ∃ F : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R),
      (∀ s x y, expand R n (F s x y) = famCor p ω (fun i => t (j i)) s x y) ∧
        IsNormalizedMatrix (familyOperator (fun i => e (j i)) F) := by
  have hπ (s : Fin n → ℕ) (x y : Fin n → I) (i : Fin n) := hp (j i) (s i) (x i) (y i)
  refine ⟨fun s x y => elementSign p R x y • ratCor ω fun i => t (j i) (s i) (x i) (y i), fun s x y => ?_,
    isNormalizedMatrix_familyOperator (fun x y => ?_) fun s x y => Submodule.smul_mem _ _
      (ratCor_mem_of_homogeneous hG hω (hπ s x y) fun i => ht (j i) (s i) (x i) (y i))⟩
  · obtain ⟨f, -, hf⟩ := exists_rational_cor_of_homogeneous hG hω (hπ s x y) fun i => ht (j i) (s i) (x i) (y i)
    rw [expand_smul, expand_ratCor ⟨f, hf⟩, famCor]
  · have h1 : ratCor ω (fun i => t (j i) ((0 : Fin n → ℕ) i) (x i) (y i)) = if x = y then 1 else 0 := by
      refine ratCor_eq ?_
      simp only [Pi.zero_apply, h0]
      rw [cor_smul_all, cor_vac, hω', map_one, mul_one]
      split_ifs with h
      · subst h; simp only [dl_self, Finset.prod_const_one, map_one]
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (dl_ne hi), map_zero, map_zero]
    rw [h1]
    split_ifs with h
    · subst h; rw [elementSign, orderSign_self, one_smul]
    · exact smul_zero _

/-- **Miura families have spin Calogero correlators**, for all parities of the matrix indices. Let `V` have a grading of
CFT type, let `ω` be the vacuum expectation value, which vanishes on the odd vectors, and let `u^{ab}` and `v^{ab}` be
vectors of the weights one and two and of the parity `|a| + |b|`. For every `j` let `tⱼ` be a Miura family of one of the
two kinds for these vectors, with the mass `eⱼ` and the exponent `λⱼ`, such that `tⱼₛ` has the weight `s`. Let families
of the same kind have the same mass, and let the masses `μ` and `ν` of the two kinds satisfy `μ + ν + (K₁ - K₂)ε = 0`,
where `K₁` is the number of the even indices and `K₂` the number of the odd ones. -/
theorem hasSpinCalogeroCorrelators_of_isMatrixMiura [Nontrivial I] {ε : R} {u v : I → I → V}
    (hodd : ∀ w : V, ω (proj (𝕜 := R) .odd w) = 0) (hu : ∀ a b, u a b ∈ G.wt 1)
    (hu' : ∀ a b, proj (𝕜 := R) (p a + p b) (u a b) = u a b) (hv : ∀ a b, a ≠ b → v a b ∈ G.wt 2)
    (hv' : ∀ a b, a ≠ b → proj (𝕜 := R) (p a + p b) (v a b) = v a b)
    {kind : κ → Bool} {τ : κ → R} {e : κ → Rˣ} {lam : κ → R}
    (H : ∀ j, IsMatrixMiura p ε u v (kindData p (kind j) (τ j)) (e j : R) (lam j) (t j))
    (h₁ : ∀ i j, kind i = kind j → e i = e j)
    (h₂ : ∀ i j, kind i ≠ kind j → (e i : R) + e j + sdim R p * ε = 0) :
    HasSpinCalogeroCorrelators p ω ε kind e lam t := .of_charge h₁ h₂ fun n j => by
  obtain ⟨F, hF, hN⟩ := exists_isNormalizedMatrix_of_wt hG hω hω' h0 ht hp e j
  exact ⟨F, hF, hN, fun a b hab => commutesWith_twoKindCharge (fun i => H (j i)) hodd hu' hv'
    (fun a b => killsCreation_of_wt hG hω zero_lt_one (hu a b))
    (fun a b hab => functional_prod_eq_zero hG hω (by norm_num) (hv a b hab)) hF hab⟩

end Grading

end RectangularW.Super
