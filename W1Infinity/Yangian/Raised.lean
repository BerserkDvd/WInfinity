module

public import W1Infinity.Parameters
public import W1Infinity.Yangian.Relations
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Raising operators and polynomial annihilators for the affine Yangian

The spaces `raisedFrom` are spanned by products of raising operators applied to a subspace.
The relations let us move a Cartan mode or a lowering operator past the first raising operator and then
argue by induction on the number of factors.

For a polynomial `p` let `E(p) = ∑ⱼ pⱼ e_j`. Suppose that `E(Dq)w = 0` for every polynomial `q`.
By `polyOp_apply_eq_zero` the polynomial `D(X) D(X - ε₁) D(X - ε₂) D(X - ε₃)` works for every `e_k w`.
This follows from the cubic relation between two raising operators. In particular, having a nonzero
annihilator is preserved by the raising operators (`IsBounded.apply`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The span of the vectors `e_{j₁} ⋯ e_{jₙ} w` -/

namespace Yangian

section Raised

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The span of the vectors `e_{j₁} ⋯ e_{jₙ} w` with `w ∈ S`. -/
@[reducible] def raisedFrom (E : ℕ → Module.End R M) (S : Submodule R M) : ℕ → Submodule R M
  | 0 => S
  | n + 1 => ⨆ j, (raisedFrom E S n).map (E j)

/-- The span of the vectors `e_{j₁} ⋯ e_{jₙ} v`. -/
abbrev raised (E : ℕ → Module.End R M) (v : M) : ℕ → Submodule R M := raisedFrom E (Submodule.span R {v})

variable {σ₂ σ₃ : R} {E F Ψ : ℕ → Module.End R M} {S : Submodule R M} {v : M}

/-- The operators `e_j` map `raisedFrom E S n` to `raisedFrom E S (n + 1)`. -/
theorem apply_mem_raisedFrom (j n : ℕ) {w : M} (hw : w ∈ raisedFrom E S n) : E j w ∈ raisedFrom E S (n + 1) :=
  Submodule.mem_iSup_of_mem j ⟨w, hw, rfl⟩

/-- The operators `e_j` map level `n` to level `n + 1`. -/
theorem apply_mem_raised (j n : ℕ) {w : M} (hw : w ∈ raised E v n) : E j w ∈ raised E v (n + 1) :=
  apply_mem_raisedFrom j n hw

/-- To prove a property of the vectors of `raisedFrom E S (n + 1)`, it is enough to consider the vectors `e_j w`. -/
theorem raisedFrom_succ_le {n : ℕ} {N : Submodule R M} (h : ∀ j, ∀ w ∈ raisedFrom E S n, E j w ∈ N) :
    raisedFrom E S (n + 1) ≤ N := iSup_le fun j => Submodule.map_le_iff_le_comap.mpr fun w hw => h j w hw

/-- To prove a property of the vectors of level `n + 1`, it is enough to consider the vectors `e_j w`. -/
theorem raised_succ_le {n : ℕ} {N : Submodule R M} (h : ∀ j, ∀ w ∈ raised E v n, E j w ∈ N) :
    raised E v (n + 1) ≤ N := raisedFrom_succ_le h

/-- A linear map `f` that commutes with the `e_j` maps the span of the `e_{j₁} ⋯ e_{jₙ} v` onto the span of the
`e_{j₁} ⋯ e_{jₙ} f(v)`. -/
theorem map_raised {M' : Type*} [AddCommGroup M'] [Module R M'] {E' : ℕ → Module.End R M'} {f : M →ₗ[R] M'}
    (hf : ∀ j x, f (E j x) = E' j (f x)) (v : M) (n : ℕ) : (raised E v n).map f = raised E' (f v) n := by
  induction n with
  | zero => rw [Submodule.map_span, Set.image_singleton]
  | succ n ih =>
    have e : ∀ j, f ∘ₗ E j = E' j ∘ₗ f := fun j => LinearMap.ext (hf j)
    rw [Submodule.map_iSup]
    exact iSup_congr fun j => by rw [← Submodule.map_comp, e, Submodule.map_comp, ih]

/-- If the operators `ψ_m` preserve a subspace `N`, and the `e_j` map it to `N'`, then the commutators `[ψ_m, e_j]` map
`N` to `N'`. -/
theorem Relations.psi_mem (h : Relations σ₂ σ₃ E F Ψ) {N N' : Submodule R M} (hN : ∀ m, ∀ w ∈ N, Ψ m w ∈ N)
    (hE : ∀ j, ∀ w ∈ N, E j w ∈ N') (m : ℕ) : ∀ j, ∀ w ∈ N, ⁅Ψ m, E j⁆ w ∈ N' := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j w hw
    match m with
    | 0 => rw [h.psi0_e]; exact N'.zero_mem
    | 1 => rw [h.psi1_e]; exact N'.zero_mem
    | 2 => rw [h.psi2_e]; exact N'.smul_mem _ (hE j w hw)
    | m + 3 =>
      have e := h.psie m j
      have e1 : ⁅Ψ (m + 3), E j⁆ = (3 : R) • ⁅Ψ (m + 2), E (j + 1)⁆ - (3 : R) • ⁅Ψ (m + 1), E (j + 2)⁆ +
          ⁅Ψ m, E (j + 3)⁆ - σ₂ • (⁅Ψ (m + 1), E j⁆ - ⁅Ψ m, E (j + 1)⁆) +
            σ₃ • (⁅Ψ m, E j⁆ + (2 : R) • (E j * Ψ m)) := by
        have e2 : anti (Ψ m) (E j) = ⁅Ψ m, E j⁆ + (2 : R) • (E j * Ψ m) := by
          rw [anti, Ring.lie_def]; module
        rw [cubic, e2] at e
        linear_combination (norm := module) e
      rw [e1]
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp]
      have i0 := fun j => ih m (by omega) j w hw
      have i1 := fun j => ih (m + 1) (by omega) j w hw
      exact N'.add_mem (N'.sub_mem (N'.add_mem (N'.sub_mem (N'.smul_mem _ (ih (m + 2) (by omega) _ w hw))
        (N'.smul_mem _ (i1 _))) (i0 _)) (N'.smul_mem _ (N'.sub_mem (i1 _) (i0 _))))
          (N'.smul_mem _ (N'.add_mem (i0 _) (N'.smul_mem _ (hE j _ (hN m w hw)))))

/-- If the operators `ψ_m` preserve `S`, then they preserve the spaces `raisedFrom E S n`. -/
theorem Relations.psi_mem_raisedFrom (h : Relations σ₂ σ₃ E F Ψ) (hS : ∀ m, ∀ w ∈ S, Ψ m w ∈ S) (n m : ℕ) :
    ∀ w ∈ raisedFrom E S n, Ψ m w ∈ raisedFrom E S n := by
  induction n generalizing m with
  | zero => exact hS m
  | succ n ih =>
    refine raisedFrom_succ_le (N := (raisedFrom E S (n + 1)).comap (Ψ m)) fun j w hw => ?_
    have e : Ψ m (E j w) = ⁅Ψ m, E j⁆ w + E j (Ψ m w) := by
      rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, sub_add_cancel]
    rw [Submodule.mem_comap, e]
    exact Submodule.add_mem _ (h.psi_mem ih (fun j w hw => apply_mem_raisedFrom j n hw) m j w hw)
      (apply_mem_raisedFrom j n (ih m w hw))

/-- If the operators `ψ_m` preserve `S` and `f₀` annihilates it, then `f₀` maps `raisedFrom E S (n + 1)` to
`raisedFrom E S n`. -/
theorem Relations.f_mem_raisedFrom (h : Relations σ₂ σ₃ E F Ψ) (hS : ∀ m, ∀ w ∈ S, Ψ m w ∈ S) (hf : ∀ w ∈ S, F 0 w = 0)
    (n : ℕ) : ∀ w ∈ raisedFrom E S (n + 1), F 0 w ∈ raisedFrom E S n := by
  have e : ∀ j w, F 0 (E j w) = E j (F 0 w) - Ψ j w := fun j w => by
    have := LinearMap.congr_fun (h.ef j 0) w
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, add_zero] at this
    rw [← this, sub_sub_cancel]
  induction n with
  | zero =>
    refine raisedFrom_succ_le (N := (raisedFrom E S 0).comap (F 0)) fun j w hw => ?_
    rw [Submodule.mem_comap, e, hf w hw, map_zero, zero_sub]
    exact Submodule.neg_mem _ (hS j w hw)
  | succ n ih =>
    refine raisedFrom_succ_le (N := (raisedFrom E S (n + 1)).comap (F 0)) fun j w hw => ?_
    rw [Submodule.mem_comap, e]
    exact Submodule.sub_mem _ (apply_mem_raisedFrom j n (ih w hw)) (h.psi_mem_raisedFrom hS (n + 1) j w hw)

end Raised

/-! ### Vectors that are annihilated by the multiples of a polynomial -/

section Polynomials

open Polynomial
open scoped TensorProduct

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- The operator `E(q) = ∑ⱼ qⱼ e_j` for a polynomial `q`. -/
def polyOp (E : ℕ → Module.End K M) : K[X] →ₗ[K] Module.End K M :=
  Polynomial.lsum fun j => LinearMap.toSpanSingleton K _ (E j)

/-- `E(cXʲ) = c e_j`. -/
theorem polyOp_monomial (E : ℕ → Module.End K M) (j : ℕ) (c : K) : polyOp E (monomial j c) = c • E j := by
  rw [polyOp, Polynomial.lsum_apply, Polynomial.sum_monomial_index]
  · rfl
  · exact map_zero _

/-- `E(Xʲ) = e_j`. -/
theorem polyOp_X_pow (E : ℕ → Module.End K M) (j : ℕ) : polyOp E (X ^ j) = E j := by
  rw [X_pow_eq_monomial, polyOp_monomial, one_smul]

/-- The operators `E(q) = ∑ⱼ qⱼe_j` map level `n` to level `n + 1`. -/
theorem polyOp_mem_raised {E : ℕ → Module.End K M} {v : M} (q : K[X]) {n : ℕ} {w : M} (hw : w ∈ raised E v n) :
    polyOp E q w ∈ raised E v (n + 1) := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hq hr
  | monomial j c => rw [polyOp_monomial]; exact Submodule.smul_mem _ _ (apply_mem_raised j n hw)

/-- The vector `w` is annihilated by the multiples of a polynomial `D ≠ 0`: `∑ⱼ (Dq)ⱼ e_j w = 0` for all `q`. -/
def IsBounded (E : ℕ → Module.End K M) (w : M) : Prop := ∃ D : K[X], D ≠ 0 ∧ ∀ q, polyOp E (D * q) w = 0

namespace Bounded

variable {E : ℕ → Module.End K M} {w : M} {ε₁ ε₂ : K}

/-- The map `p ⊗ q ↦ E(p)E(q)w`. -/
def pairMap (E : ℕ → Module.End K M) (w : M) : K[X] ⊗[K] K[X] →ₗ[K] M :=
  TensorProduct.lift ((polyOp E).compl₂ ((polyOp E).flip w))

/-- The value on a pure tensor. -/
theorem pairMap_tmul (p q : K[X]) : pairMap E w (p ⊗ₜ q) = polyOp E p (polyOp E q w) := rfl

/-- The element `P(x, y) = (x - y - ε₁)(x - y - ε₂)(x - y - ε₃)` of `K[x, y]`. -/
def boxPoly (ε₁ ε₂ : K) : K[X] ⊗[K] K[X] :=
  (X ⊗ₜ 1 - 1 ⊗ₜ X - algebraMap K _ ε₁) * (X ⊗ₜ 1 - 1 ⊗ₜ X - algebraMap K _ ε₂) *
    (X ⊗ₜ 1 - 1 ⊗ₜ X - algebraMap K _ (eps₃ ε₁ ε₂))

/-- The expansion of `P(x, y) xⁱyʲ`. -/
theorem boxPoly_mul (i j : ℕ) : boxPoly ε₁ ε₂ * ((X ^ i : K[X]) ⊗ₜ[K] (X ^ j : K[X])) =
    (X ^ (i + 3)) ⊗ₜ (X ^ j) - (3 : K) • ((X ^ (i + 2)) ⊗ₜ (X ^ (j + 1))) + (3 : K) • ((X ^ (i + 1)) ⊗ₜ (X ^ (j + 2))) -
      (X ^ i) ⊗ₜ (X ^ (j + 3)) + sigma₂ ε₁ ε₂ • ((X ^ (i + 1)) ⊗ₜ (X ^ j) - (X ^ i) ⊗ₜ (X ^ (j + 1))) -
        sigma₃ ε₁ ε₂ • ((X ^ i) ⊗ₜ (X ^ j)) := by
  have h : ∀ m n : ℕ, ((X ^ m : K[X]) ⊗ₜ[K] (X ^ n : K[X])) = (X ⊗ₜ 1) ^ m * (1 ⊗ₜ X) ^ n := fun m n => by
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have e : algebraMap K (K[X] ⊗[K] K[X]) (eps₃ ε₁ ε₂) = -algebraMap K _ ε₁ - algebraMap K _ ε₂ := by
    rw [eps₃, map_sub, map_neg]
  have hs : ∀ (c : K) (z : K[X] ⊗[K] K[X]), c • z = algebraMap K _ c * z := fun c z => by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  simp only [h, boxPoly, hs, sigma₂, sigma₃, map_add, map_mul, e, map_ofNat]
  ring

/-- The relation between the `e_j`: `E(P(x, y) xⁱyʲ) = -E(P(x, y) xʲyⁱ)`. -/
theorem pairMap_box (hE : ∀ i j, cubic (sigma₂ ε₁ ε₂) E E i j - sigma₃ ε₁ ε₂ • anti (E i) (E j) = 0)
    (s : K[X] ⊗[K] K[X]) : pairMap E w (boxPoly ε₁ ε₂ * s) =
      -pairMap E w (boxPoly ε₁ ε₂ * Algebra.TensorProduct.comm K K[X] K[X] s) := by
  have h : ∀ i j : ℕ, pairMap E w (boxPoly ε₁ ε₂ * ((X ^ i : K[X]) ⊗ₜ[K] (X ^ j : K[X]))) =
      -pairMap E w (boxPoly ε₁ ε₂ * ((X ^ j : K[X]) ⊗ₜ[K] (X ^ i : K[X]))) := fun i j => by
    have h1 := LinearMap.congr_fun (hE i j) w
    simp only [cubic, anti, Ring.lie_def, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      mul_apply_eq_comp, LinearMap.zero_apply] at h1
    rw [boxPoly_mul, boxPoly_mul]
    simp only [map_add, map_sub, map_smul, pairMap_tmul, polyOp_X_pow]
    linear_combination (norm := module) h1
  induction s using TensorProduct.inductionOn with
  | add s s' hs hs' => rw [mul_add, map_add, hs, hs', map_add, mul_add, map_add, neg_add]
  | tmul p q =>
    rw [Algebra.TensorProduct.comm_tmul]
    induction p using Polynomial.induction_on' with
    | add p p' hp hp' =>
      rw [TensorProduct.add_tmul, mul_add, map_add, hp, hp', TensorProduct.tmul_add, mul_add, map_add, neg_add]
    | monomial i a =>
      induction q using Polynomial.induction_on' with
      | add q q' hq hq' =>
        rw [TensorProduct.tmul_add, mul_add, map_add, hq, hq', TensorProduct.add_tmul, mul_add, map_add, neg_add]
      | monomial j b =>
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, ← smul_eq_C_mul,
          TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul, mul_smul_comm, mul_smul_comm, map_smul, map_smul,
          h i j, smul_neg, mul_comm b a]

/-- If `E(Dq)w = 0` for all polynomials `q`, then `E(Cq)e_k w = 0` for all `q` and `k`, where
`C(X) = D(X) D(X - ε₁) D(X - ε₂) D(X - ε₃)`. -/
theorem _root_.W1Infinity.Yangian.polyOp_apply_eq_zero
    (hE : ∀ i j, cubic (sigma₂ ε₁ ε₂) E E i j - sigma₃ ε₁ ε₂ • anti (E i) (E j) = 0) {D : K[X]}
    (h : ∀ q, polyOp E (D * q) w = 0) (k : ℕ) (q : K[X]) :
    polyOp E (D * (taylor (-ε₁) D * taylor (-ε₂) D * taylor (-eps₃ ε₁ ε₂) D) * q) (E k w) = 0 := by
  -- the multiples of `D(y)` and of `D(x)P(x, y)` are mapped to zero
  have h1 : ∀ s, pairMap E w (1 ⊗ₜ D * s) = 0 := fun s => by
    induction s using TensorProduct.inductionOn with
    | add s s' hs hs' => rw [mul_add, map_add, hs, hs', add_zero]
    | tmul p q => rw [Algebra.TensorProduct.tmul_mul_tmul, pairMap_tmul, h, map_zero]
  have h2 : ∀ s, pairMap E w (boxPoly ε₁ ε₂ * (D ⊗ₜ 1 * s)) = 0 := fun s => by
    rw [pairMap_box hE, map_mul (Algebra.TensorProduct.comm K K[X] K[X]), Algebra.TensorProduct.comm_tmul,
      mul_left_comm, h1, neg_zero]
  -- `D(x - ε) = D(y) + (x - y - ε)G`
  have h3 : ∀ ε : K, ∃ G : K[X] ⊗[K] K[X],
      (taylor (-ε) D) ⊗ₜ[K] (1 : K[X]) = 1 ⊗ₜ D + (X ⊗ₜ 1 - 1 ⊗ₜ X - algebraMap K _ ε) * G := fun ε => by
    have e1 : (taylor (-ε) D) ⊗ₜ[K] (1 : K[X]) = aeval ((X : K[X]) ⊗ₜ[K] (1 : K[X]) - algebraMap K _ ε) D := by
      have h4 : (taylor (-ε) D) ⊗ₜ[K] (1 : K[X]) =
          (Algebra.TensorProduct.includeLeft : K[X] →ₐ[K] K[X] ⊗[K] K[X]) (taylor (-ε) D) := rfl
      have h5 : (Algebra.TensorProduct.includeLeft : K[X] →ₐ[K] K[X] ⊗[K] K[X]) (X + C (-ε)) =
          (X : K[X]) ⊗ₜ[K] (1 : K[X]) - algebraMap K _ ε := by
        rw [map_add, C_neg, map_neg, ← sub_eq_add_neg]
        exact congrArg _ (AlgHom.commutes _ ε)
      rw [h4, taylor_apply, comp_eq_aeval, ← aeval_algHom_apply, h5]
    have e2 : (1 : K[X]) ⊗ₜ[K] D = aeval ((1 : K[X]) ⊗ₜ[K] (X : K[X])) D := by
      have : (1 : K[X]) ⊗ₜ[K] D = (Algebra.TensorProduct.includeRight : K[X] →ₐ[K] K[X] ⊗[K] K[X]) D := rfl
      rw [this, ← aeval_X_left_apply D, ← aeval_algHom_apply]
      simp
    obtain ⟨G, hG⟩ := sub_dvd_eval_sub ((X : K[X]) ⊗ₜ[K] (1 : K[X]) - algebraMap K _ ε) ((1 : K[X]) ⊗ₜ[K] (X : K[X]))
      (D.map (algebraMap K (K[X] ⊗[K] K[X])))
    refine ⟨G, ?_⟩
    rw [e1, e2, aeval_def, aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map]
    linear_combination hG
  obtain ⟨G₁, hG₁⟩ := h3 ε₁
  obtain ⟨G₂, hG₂⟩ := h3 ε₂
  obtain ⟨G₃, hG₃⟩ := h3 (eps₃ ε₁ ε₂)
  have e : ∀ p p' : K[X], (p * p') ⊗ₜ[K] (1 : K[X]) = p ⊗ₜ 1 * p' ⊗ₜ 1 := fun p p' => by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have key : polyOp E (D * (taylor (-ε₁) D * taylor (-ε₂) D * taylor (-eps₃ ε₁ ε₂) D) * q) (E k w) =
      pairMap E w ((D * (taylor (-ε₁) D * taylor (-ε₂) D * taylor (-eps₃ ε₁ ε₂) D)) ⊗ₜ 1 * q ⊗ₜ (X ^ k)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, pairMap_tmul, polyOp_X_pow]
  have split : (D * (taylor (-ε₁) D * taylor (-ε₂) D * taylor (-eps₃ ε₁ ε₂) D)) ⊗ₜ[K] (1 : K[X]) * q ⊗ₜ[K] (X ^ k) =
      boxPoly ε₁ ε₂ * (D ⊗ₜ 1 * (G₁ * G₂ * G₃ * q ⊗ₜ (X ^ k))) + 1 ⊗ₜ D * (D ⊗ₜ 1 * q ⊗ₜ (X ^ k) *
        ((taylor (-ε₂) D) ⊗ₜ 1 * (taylor (-eps₃ ε₁ ε₂) D) ⊗ₜ 1 +
          (X ⊗ₜ 1 - 1 ⊗ₜ X - algebraMap K _ ε₁) * G₁ * ((taylor (-eps₃ ε₁ ε₂) D) ⊗ₜ 1 +
            (X ⊗ₜ 1 - 1 ⊗ₜ X - algebraMap K _ ε₂) * G₂))) := by
    rw [e, e, e, hG₁, hG₂, hG₃, boxPoly]
    ring
  rw [key, split, map_add, h2, h1, add_zero]

/-- If the multiples of a polynomial `D ≠ 0` annihilate `w`, then the multiples of the polynomial
`D(X) D(X - ε₁) D(X - ε₂) D(X - ε₃)` annihilate all vectors `e_k w`. -/
theorem _root_.W1Infinity.Yangian.IsBounded.apply
    (hE : ∀ i j, cubic (sigma₂ ε₁ ε₂) E E i j - sigma₃ ε₁ ε₂ • anti (E i) (E j) = 0) (hw : IsBounded E w) (k : ℕ) :
    IsBounded E (E k w) := by
  obtain ⟨D, hD, h⟩ := hw
  have ht : ∀ ε : K, taylor ε D ≠ 0 := fun ε => (taylor_eq_zero ε D).not.mpr hD
  exact ⟨_, mul_ne_zero hD (mul_ne_zero (mul_ne_zero (ht _) (ht _)) (ht _)), polyOp_apply_eq_zero hE h k⟩

end Bounded

end Polynomials

end Yangian

end W1Infinity
