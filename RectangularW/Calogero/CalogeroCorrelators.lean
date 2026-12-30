module

public import RectangularW.Calogero.KindFamilies
public import VertexAlgebraTools.Correlators.Reconstruction
public import VertexAlgebraTools.Conformal.Gradings

import VertexAlgebraTools.Correlators.Rationality

/-!
# Fields whose correlators commute with a spin Calogero Hamiltonian

Let `V` be a vertex algebra with a linear functional `ω`, which defines correlators. For `j` in an index set let
`tⱼ₀, tⱼ₁, …` be matrices of vectors of `V`, with rows and columns in a finite set `I` with `K ≥ 2` elements. They
define matrices of operators

`Mⱼ(x) = ∑ₛ tⱼₛ(x) (-eⱼ∂)^{λⱼ-s}`,

each with a mass `eⱼ`, an exponent `λⱼ` and one of two kinds. The fields have *spin Calogero correlators*
(`HasSpinCalogeroCorrelators`) if every correlator `⟨M_{j₀}(x₀) ⋯ M_{j_{n-1}}(x_{n-1})⟩` is a normalized matrix of
operators that commutes with the spin Calogero Hamiltonian for particles of these kinds and masses. For the Hamiltonian
see `VertexAlgebraTools.DifferentialOperators.TwoKinds`, and for normalized matrices
`VertexAlgebraTools.DifferentialOperators.MatrixUniqueness`.

* `HasSpinCalogeroCorrelators.sameCorrelators`: **the kinds, the masses and the exponents determine the correlators.**
  The same holds for a single correlator (`IsSpinCalogeroCorrelator.famCor_eq`).
* `HasSpinCalogeroCorrelators.of_charge`: if the masses of the two kinds satisfy `μ + ν + Kε = 0`, it is enough that the
  correlators commute with the operators of first order `Q^{ab}`, `a ≠ b`.
* `hasSpinCalogeroCorrelators_of_isMatrixMiura`: **Miura families of the two kinds have spin Calogero correlators**, if
  `V` has a grading of CFT type and `ω` is the vacuum expectation value.
* `exists_isNormalizedMatrix_of_wt`: in this case the correlators of fields of the weights `0, 1, 2, …` are normalized.

*Proof.* A normalized matrix with given exponents that commutes with the Hamiltonian is unique
(`eq_of_twoKindCalogero`), and it determines the correlators (`familyOperator_injective`). For the third statement see
`RectangularW.Calogero.KindFamilies`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Calogero Ser
open PsiDS

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I]

omit [Algebra ℚ R] [DecidableEq I] [Fintype I] in
/-- The operator `∑ₛ F(s) ∏ᵢ (-eᵢ∂ᵢ)^(-sᵢ)` determines the matrices `F(s)`, because the `eᵢ` are units. -/
theorem familyOperator_injective {n : ℕ} {e : Fin n → Rˣ} : Function.Injective (familyOperator (I := I) e) :=
  fun F G h => funext fun s => Matrix.ext fun x y => by
    have h1 := congrArg (fun A : MultivarPsiDO n R => coeffFam A s) (congrFun (congrFun h x) y)
    simp only [familyOperator, coeffFam_ofFam] at h1
    have hu : IsUnit (invPow (fun i : Fin n => -e i) s) := by
      refine IsUnit.of_mul_eq_one (∏ i, ((-e i : Rˣ) : R) ^ s i) ?_
      rw [invPow, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => by rw [← mul_pow, Units.inv_mul, one_pow]
    exact hu.smul_left_cancel.mp h1

variable {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] {W : Type*} [AddCommGroup W] [Module R W]
  [VertexAlgebra R W] {κ : Type*}

/-- **A spin Calogero correlator.** For every `j ∈ κ` let `tⱼ` be a sequence of matrices of vectors of a vertex algebra.
They define the operators `Mⱼ(x) = ∑ₛ tⱼₛ(x) (-eⱼ∂)^{λⱼ-s}` with the mass `eⱼ` and the exponent `λⱼ`. The kind of `Mⱼ`
is `true` or `false`. The condition on a sequence `j₀, …, j_{n-1}` is that the correlator
`⟨M_{j₀}(x₀) ⋯ M_{j_{n-1}}(x_{n-1})⟩`, formed with the functional `ω`, is the expansion of a normalized matrix of
operators that commutes with the spin Calogero Hamiltonian for particles of these kinds and masses. -/
def IsSpinCalogeroCorrelator (ω : V →ₗ[R] R) (ε : R) (kind : κ → Bool) (e : κ → Rˣ) (lam : κ → R)
    (t : κ → ℕ → I → I → V) {n : ℕ} (j : Fin n → κ) : Prop :=
  ∃ F : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R),
    (∀ s x y, expand R n (F s x y) = famCor ω (fun i => t (j i)) s x y) ∧
      IsNormalizedMatrix (familyOperator (fun i => e (j i)) F) ∧
        MatrixCommutesWith (kindCalogero (fun i => e (j i)) ε fun i => kind (j i)) (fun i => lam (j i))
          (familyOperator (fun i => e (j i)) F)

/-- **Fields with spin Calogero correlators**: the correlators `⟨M_{j₀}(x₀) ⋯ M_{j_{n-1}}(x_{n-1})⟩` for all `n` and all
sequences `j₀, …, j_{n-1}` satisfy the condition `IsSpinCalogeroCorrelator`. -/
def HasSpinCalogeroCorrelators (ω : V →ₗ[R] R) (ε : R) (kind : κ → Bool) (e : κ → Rˣ) (lam : κ → R)
    (t : κ → ℕ → I → I → V) : Prop :=
  ∀ (n : ℕ) (j : Fin n → κ), IsSpinCalogeroCorrelator ω ε kind e lam t j

variable {ω : V →ₗ[R] R} {ω' : W →ₗ[R] R} {ε : R} {kind : κ → Bool} {e : κ → Rˣ} {lam : κ → R} {t : κ → ℕ → I → I → V}
  {t' : κ → ℕ → I → I → W}

/-- **The kinds, the masses and the exponents determine every single correlator** that satisfies the condition. -/
theorem IsSpinCalogeroCorrelator.famCor_eq {n : ℕ} {j : Fin n → κ} (h : IsSpinCalogeroCorrelator ω ε kind e lam t j)
    (h' : IsSpinCalogeroCorrelator ω' ε kind e lam t' j) :
    famCor ω (fun i => t (j i)) = famCor ω' fun i => t' (j i) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  obtain ⟨F', h1', h2', h3'⟩ := h'
  obtain rfl : F = F' := familyOperator_injective (eq_of_twoKindCalogero (fun i => (e _).isUnit) h2 h2' h3 h3')
  exact funext fun s => Matrix.ext fun x y => (h1 s x y).symm.trans (h1' s x y)

namespace HasSpinCalogeroCorrelators

/-- **The Hamiltonian and the exponents determine the correlators.** Two families of fields, possibly in different
vertex algebras, that have spin Calogero correlators with the same data have the same correlators. -/
theorem sameCorrelators (h : HasSpinCalogeroCorrelators ω ε kind e lam t)
    (h' : HasSpinCalogeroCorrelators ω' ε kind e lam t') :
    SameCorrelators ω ω' (fun p : κ × ℕ × I × I => t p.1 p.2.1 p.2.2.1 p.2.2.2)
      fun p : κ × ℕ × I × I => t' p.1 p.2.1 p.2.2.1 p.2.2.2 := fun n c =>
  congrFun (congrFun (congrFun ((h n fun i => (c i).1).famCor_eq (h' n fun i => (c i).1)) fun i => (c i).2.1)
    fun i => (c i).2.2.1) fun i => (c i).2.2.2

/-- Homomorphisms that preserve the functionals preserve spin Calogero correlators. -/
theorem map (h : HasSpinCalogeroCorrelators ω ε kind e lam t) (φ : VertexAlgHom R V W) (hφ : ∀ v, ω' (φ v) = ω v) :
    HasSpinCalogeroCorrelators ω' ε kind e lam fun j s a b => φ (t j s a b) := fun n j => by
  obtain ⟨F, h1, h2⟩ := h n j
  refine ⟨F, fun s x y => (h1 s x y).trans ?_, h2⟩
  have h3 := cor_hom φ hφ (fun i => t (j i) (s i) (x i) (y i)) (vac (𝕜 := R))
  rw [VertexAlgHom.map_vac] at h3
  exact h3.symm

/-- A part of the operators also has spin Calogero correlators. -/
theorem comp {κ' : Type*} (h : HasSpinCalogeroCorrelators ω ε kind e lam t) (g : κ' → κ) :
    HasSpinCalogeroCorrelators ω ε (kind ∘ g) (e ∘ g) (lam ∘ g) fun j => t (g j) := fun n j => h n fun i => g (j i)

/-- **Operators of first order.** Let the masses of operators of the same kind be equal, and let the masses `μ` and `ν`
of operators of different kinds satisfy `μ + ν + Kε = 0`. It is enough to assume that the correlators are normalized and
commute with the operators of first order `twoKindCharge` for `a ≠ b`. -/
theorem of_charge [Nontrivial I] (h₁ : ∀ i j, kind i = kind j → e i = e j)
    (h₂ : ∀ i j, kind i ≠ kind j → (e i : R) + e j + Fintype.card I * ε = 0)
    (h : ∀ (n : ℕ) (j : Fin n → κ), ∃ F : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R),
      (∀ s x y, expand R n (F s x y) = famCor ω (fun i => t (j i)) s x y) ∧
        IsNormalizedMatrix (familyOperator (fun i => e (j i)) F) ∧ ∀ a b : I, a ≠ b →
          MatrixCommutesWith (twoKindCharge (fun i => (e (j i) : R)) ε (fun i => kind (j i)) a b) (fun i => lam (j i))
            (familyOperator (fun i => e (j i)) F)) : HasSpinCalogeroCorrelators ω ε kind e lam t := fun n j => by
  obtain ⟨F, hF, hN, hQ⟩ := h n j
  exact ⟨F, hF, hN, MatrixCommutesWith.twoKindCalogero (isTwoKinds_kindCoupling (fun _ _ => h₁ _ _) fun _ _ => h₂ _ _)
    (fun i => (e (j i)).isUnit) hN hQ⟩

end HasSpinCalogeroCorrelators

/-! ### Vertex algebras with a grading -/

section Grading

variable {G : VertexAlgebraTools.WeightGrading R V} (hG : G.CFTType) {ω : V →ₗ[R] R} (hω : ∀ d ≠ 0, ∀ x ∈ G.wt d,
  ω x = 0)
  (hω' : ω (vac (𝕜 := R)) = 1) {t : κ → ℕ → I → I → V} (h0 : ∀ j a b, t j 0 a b = dl R a b • vac (𝕜 := R))
  (ht : ∀ j (s : ℕ) a b, t j s a b ∈ G.wt s)
include hG hω hω' h0 ht

omit [Fintype I] in
/-- **For fields of the weights `0, 1, 2, …` the correlators are normalized.** Let `V` have a grading of CFT type, let
`ω` be the vacuum expectation value, let `t₀` be the identity matrix, and let the matrix elements of `tₛ` have the
weight `s`. -/
theorem exists_isNormalizedMatrix_of_wt (e : κ → Rˣ) {n : ℕ} (j : Fin n → κ) :
    ∃ F : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R),
      (∀ s x y, expand R n (F s x y) = famCor ω (fun i => t (j i)) s x y) ∧
        IsNormalizedMatrix (familyOperator (fun i => e (j i)) F) := by
  refine ⟨fun s x y => ratCor ω fun i => t (j i) (s i) (x i) (y i), fun s x y => ?_,
    isNormalizedMatrix_familyOperator (fun x y => ratCor_eq ?_) fun s x y =>
      ratCor_mem hG hω fun i => ht (j i) (s i) (x i) (y i)⟩
  · obtain ⟨f, -, hf⟩ := exists_rational_cor hG hω fun i => ht (j i) (s i) (x i) (y i)
    exact expand_ratCor ⟨f, hf⟩
  · simp only [Pi.zero_apply, h0]
    rw [cor_smul_all, cor_vac, hω', map_one, mul_one]
    split_ifs with h
    · subst h; simp only [dl_self, Finset.prod_const_one, map_one]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (dl_ne hi), map_zero, map_zero]

/-- **Miura families have spin Calogero correlators.** Let `V` have a grading of CFT type, let `ω` be the vacuum
expectation value, and let `u^{ab}` and `v^{ab}` be vectors of the weights one and two. For every `j` let `tⱼ` be a
Miura family of one of the two kinds for these vectors, with the mass `eⱼ` and the exponent `λⱼ`, such that `tⱼₛ` has
the weight `s`. Let families of the same kind have the same mass, and let the masses `μ` and `ν` of the two kinds
satisfy `μ + ν + Kε = 0`. -/
theorem hasSpinCalogeroCorrelators_of_isMatrixMiura [Nontrivial I] {ε : R} {u v : I → I → V} (hu : ∀ a b,
    u a b ∈ G.wt 1)
    (hv : ∀ a b, a ≠ b → v a b ∈ G.wt 2) {kind : κ → Bool} {τ : κ → R} {e : κ → Rˣ} {lam : κ → R}
    (H : ∀ j, IsMatrixMiura ε u v (kindData (kind j) (τ j)) (e j : R) (lam j) (t j))
    (h₁ : ∀ i j, kind i = kind j → e i = e j)
    (h₂ : ∀ i j, kind i ≠ kind j → (e i : R) + e j + Fintype.card I * ε = 0) :
    HasSpinCalogeroCorrelators ω ε kind e lam t := .of_charge h₁ h₂ fun n j => by
  obtain ⟨F, hF, hN⟩ := exists_isNormalizedMatrix_of_wt hG hω hω' h0 ht e j
  exact ⟨F, hF, hN, fun a b hab => commutesWith_twoKindCharge (fun i => H (j i))
    (fun a b => killsCreation_of_wt hG hω zero_lt_one (hu a b))
    (fun a b hab => functional_prod_eq_zero hG hω (by norm_num) (hv a b hab)) hF hab⟩

end Grading

end RectangularW
