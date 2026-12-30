module

public import VertexAlgebraTools.Algebra.IteratedCommutators

/-!
# The affine Yangian of `gl₁`: relations and the data from which they are proved

`Relations σ₂ σ₃ E F Ψ` is the presentation of the affine Yangian of `gl₁` by `e_j`, `f_j`, `ψ_j`, for elements of an
associative algebra. It is the one of Tsymbaliuk, arXiv:1404.5240, §1.3, with the parameters `hᵢ = εᵢ`. The algebra
comes from Schiffmann and Vasserot, arXiv:1202.2756, and Maulik and Okounkov, arXiv:1211.1287. Gaiotto and Rapčák,
arXiv:2012.04118, Appendix A.3, have the same relations, up to one index. In `Sym [e_i, [e_j, e_{k+1}]] = 0` the last
index is shifted by one, as in (Y6) of Tsymbaliuk, who found the relations with B. Feigin. In (A.8) it is not shifted.

All generators come from three elements `t`, `e₀`, `f₀` by `e_{j+1} = [t, e_j]`, `f_{j+1} = -[t, f_j]`,
`ψ_n = [e_n, f₀]` (`eMode`, `fMode`, `psiMode`). `Seed` is the short list of relations between them that implies
`Relations` if the base ring is a `ℚ`-algebra.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

open VertexAlgebraTools

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The relations -/

section Relations

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The anticommutator. -/
def anti (x y : A) : A := x * y + y * x

/-- The sum over the permutations of three indices. -/
def sym3 {B : Type*} [AddCommMonoid B] (F : ℕ → ℕ → ℕ → B) (i j k : ℕ) : B :=
  F i j k + F i k j + F j i k + F j k i + F k i j + F k j i

/-- The combination `[x_{i+3}, y_j] - 3[x_{i+2}, y_{j+1}] + 3[x_{i+1}, y_{j+2}] - [x_i, y_{j+3}] +
σ₂([x_{i+1}, y_j] - [x_i, y_{j+1}])` of the relations. -/
def cubic (σ₂ : R) (X Y : ℕ → A) (i j : ℕ) : A :=
  ⁅X (i + 3), Y j⁆ - (3 : R) • ⁅X (i + 2), Y (j + 1)⁆ + (3 : R) • ⁅X (i + 1), Y (j + 2)⁆ - ⁅X i, Y (j + 3)⁆ +
    σ₂ • (⁅X (i + 1), Y j⁆ - ⁅X i, Y (j + 1)⁆)

/-- **The relations of the affine Yangian of `gl₁`**, for elements `e_j = E j`, `f_j = F j`, `ψ_j = Ψ j` of an
associative algebra. -/
structure Relations (σ₂ σ₃ : R) (E F Ψ : ℕ → A) : Prop where
  ef : ∀ i j, ⁅E i, F j⁆ = Ψ (i + j)
  psipsi : ∀ i j, ⁅Ψ i, Ψ j⁆ = 0
  ee : ∀ i j, cubic σ₂ E E i j - σ₃ • anti (E i) (E j) = 0
  ff : ∀ i j, cubic σ₂ F F i j + σ₃ • anti (F i) (F j) = 0
  psie : ∀ i j, cubic σ₂ Ψ E i j - σ₃ • anti (Ψ i) (E j) = 0
  psif : ∀ i j, cubic σ₂ Ψ F i j + σ₃ • anti (Ψ i) (F j) = 0
  psi0_e : ∀ i, ⁅Ψ 0, E i⁆ = 0
  psi0_f : ∀ i, ⁅Ψ 0, F i⁆ = 0
  psi1_e : ∀ i, ⁅Ψ 1, E i⁆ = 0
  psi1_f : ∀ i, ⁅Ψ 1, F i⁆ = 0
  psi2_e : ∀ i, ⁅Ψ 2, E i⁆ = (2 : R) • E i
  psi2_f : ∀ i, ⁅Ψ 2, F i⁆ = -((2 : R) • F i)
  serre_e : ∀ i j k, sym3 (fun p q r => ⁅E p, ⁅E q, E (r + 1)⁆⁆) i j k = 0
  serre_f : ∀ i j k, sym3 (fun p q r => ⁅F p, ⁅F q, F (r + 1)⁆⁆) i j k = 0

/-- `e_j = ad(t)ʲ e₀`. -/
def eMode (t e₀ : A) : ℕ → A
  | 0 => e₀
  | j + 1 => ⁅t, eMode t e₀ j⁆

/-- `f_j = (-ad(t))ʲ f₀`. -/
def fMode (t f₀ : A) : ℕ → A
  | 0 => f₀
  | j + 1 => -⁅t, fMode t f₀ j⁆

/-- `ψ_n = [e_n, f₀]`. -/
def psiMode (t e₀ f₀ : A) (n : ℕ) : A := ⁅eMode t e₀ n, f₀⁆

/-- The commutator with the Hamiltonian `t` raises the index of an e-mode. -/
theorem lie_eMode (t e₀ : A) (j : ℕ) : ⁅t, eMode t e₀ j⁆ = eMode t e₀ (j + 1) := rfl

/-- The commutator with the Hamiltonian `t` raises the index of an f-mode, with a minus sign. -/
theorem lie_fMode (t f₀ : A) (j : ℕ) : ⁅t, fMode t f₀ j⁆ = -fMode t f₀ (j + 1) := (neg_neg _).symm

/-- The map `t ↦ -t` exchanges the two rules by which the sequences are generated. -/
theorem eMode_neg (t f₀ : A) (j : ℕ) : eMode (-t) f₀ j = fMode t f₀ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [eMode, fMode, ih, neg_lie]

/-- Negating the Hamiltonian changes the f-recursion into the e-recursion. -/
theorem fMode_neg (t e₀ : A) (j : ℕ) : fMode (-t) e₀ j = eMode t e₀ j := by rw [← eMode_neg, neg_neg]

/-- The relations between `t`, `e₀`, `f₀` from which all relations of the affine Yangian follow if `R` is a `ℚ`-algebra.
The element `ψ₀` is the scalar `p`. -/
structure Seed (σ₂ σ₃ p : R) (t e₀ f₀ : A) : Prop where
  psi_zero : psiMode t e₀ f₀ 0 = algebraMap R A p
  psi_one_e : ⁅psiMode t e₀ f₀ 1, e₀⁆ = 0
  psi_one_f : ⁅psiMode t e₀ f₀ 1, f₀⁆ = 0
  psi_two_e : ⁅psiMode t e₀ f₀ 2, e₀⁆ = (2 : R) • e₀
  psi_two_f : ⁅psiMode t e₀ f₀ 2, f₀⁆ = -((2 : R) • f₀)
  psi_three : psiMode t e₀ f₀ 3 = (6 : R) • t + (σ₃ * p) • psiMode t e₀ f₀ 2
  ee : ⁅eMode t e₀ 3, eMode t e₀ 0⁆ - (3 : R) • ⁅eMode t e₀ 2, eMode t e₀ 1⁆ +
    σ₂ • ⁅eMode t e₀ 1, eMode t e₀ 0⁆ - σ₃ • (e₀ * e₀) = 0
  ff : ⁅fMode t f₀ 3, fMode t f₀ 0⁆ - (3 : R) • ⁅fMode t f₀ 2, fMode t f₀ 1⁆ +
    σ₂ • ⁅fMode t f₀ 1, fMode t f₀ 0⁆ + σ₃ • (f₀ * f₀) = 0
  serre_e : ⁅e₀, ⁅e₀, eMode t e₀ 1⁆⁆ = 0
  serre_f : ⁅f₀, ⁅f₀, fMode t f₀ 1⁆⁆ = 0
  conserved : ∀ n, ⁅t, psiMode t e₀ f₀ n⁆ = 0

end Relations

end W1Infinity.Yangian
