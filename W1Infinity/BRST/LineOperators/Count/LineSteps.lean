module

public import W1Infinity.BRST.LineOperators.Count.EquivariantMaps
public import W1Infinity.BRST.Representations.GlRow

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# One step in the counting of equivariant maps

Let `F` be the free supercommutative algebra of the letters `t_k`, `x_a`, `y_a`. This file compares the dimensions of
the spaces of equivariant maps from `σ` to `ρ ⊗ F` (`lineMaps`) for two sets of letters that differ by the letters of
one mode. Here `ρ` is a representation of `𝔤𝔩(M+n|L)` of contravariant type `l`, and `σ` is a representation of
`𝔤𝔩(M|L)` of contravariant type `m`. The field has characteristic zero.

* `rowWeight z ρ`: the weights `∑_i (n - 1 - i)(-wt_j(z i))` of the basis vectors `j` of `ρ`, where `z i` are the `n`
  additional indices of `𝔤𝔩(M+n|L)`.
* `exists_rowStep`: **the letters `x_a₍₋D₋₁₎`, `t_k₍₋D₋₁₎`.** The dimension for the letters `x_a₍₋ᵢ₎`, `t_k₍₋ᵢ₎` with
  `i ≤ D + 1` and the weight `w` is at most a finite sum over different Young diagrams `ν` such that `ν/l` is a
  horizontal strip. The summand of `ν` is the dimension for a representation `ρ_ν` of contravariant type `ν` in the
  place of `ρ`, for the letters with `i ≤ D` and for the weight `w - (D + 1)(|ν| - |l|)`.
* `exists_colStep`: **the letters `y_a₍₋E₋₁₎`.** The dimension for the letters `y_a₍₋ᵢ₎` with `i ≤ E + 1` and the weight
  `w` is at most a finite sum over different Young diagrams `ν` such that `ν/m` is a horizontal strip. The summand of
  `ν` is the dimension for a representation `σ_ν` of contravariant type `ν` in the place of `σ`, for the letters with
  `i ≤ E` and for the weight `w - (n + E)(|ν| - |m|)`.

*Proof of the first statement.* The polynomials in the letters of the block are the direct sum of the symmetric powers
`Sym^b(V'^*)` (`LineBlocks`). So an equivariant map from `σ` to `ρ ⊗ F` is given by its components from `σ` to
`(ρ ⊗ Sym^b(V'^*)) ⊗ F`, where `F` contains only the other letters. By the Pieri rule `ρ ⊗ Sym^b(V'^*)` is a direct sum
of representations of different contravariant types `ν`, where `ν/l` is a horizontal strip with `b` boxes. Every letter
of the block contributes `D + 1` to the weight, in addition to the contribution to the weights of the basis vectors.

*Proof of the second statement.* Let `τ` be the restriction of `ρ` to `𝔤𝔩(M|L)`, or any other representation. In the
same way one obtains the components from `σ` to `(τ ⊗ Sym^b(V)) ⊗ F`. The transposition of the factor `Sym^b(V)` gives
equivariant maps from `Sym^b(V)^* ⊗ σ` to `τ ⊗ F` (`transposeMap`): the vector `s^* ⊗ u` is mapped to the component `s`
of `f(u)`, with the sign `(-1)^(|s||·|)` for the first factor. By the Pieri rule `Sym^b(V)^* ⊗ σ` is a direct sum of
representations of different contravariant types `ν`, where `ν/m` is a horizontal strip with `b` boxes
(`exists_dual_sym_tensor`). Every letter of the block has the weight `n + E`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

universe u

/-! ### Weights of the basis vectors -/

section RowWeight

variable {K : Type*} [Field K] {R : Type*} [DecidableEq R] {q : R → Parity} {J J' : Type*} {n : ℕ}

/-- **The weight of a basis vector** `j` of a representation of `𝔤𝔩(M+n|L)`: `∑_i (n - 1 - i)(-wt_j(z i))`, where the
sum runs over `n` indices `z i`, and `wt_j` is the weight of `j`. -/
def rowWeight (z : Fin n → R) (ρ : GlRep K q J) (j : J) : ℤ := ∑ i : Fin n, ((n : ℤ) - 1 - (i : ℕ)) * -ρ.wt j (z i)

/-- The operator that multiplies the basis vector `j` by `rowWeight z ρ j` is a combination of diagonal matrix units. -/
theorem wtOp_rowWeight (z : Fin n → R) (ρ : GlRep K q J) (u : J →₀ K) :
    wtOp K (rowWeight z ρ) u = ∑ i : Fin n, -((((n : ℤ) - 1 - (i : ℕ) : ℤ)) : K) • ρ.op (z i, z i) u := by
  ext j
  rw [wtOp_apply, Finsupp.finsetSum_apply, rowWeight, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.smul_apply, op_diag_apply, smul_eq_mul]
  push_cast
  ring

/-- Homomorphisms commute with the operators of the weight. -/
theorem map_wtOp_rowWeight (z : Fin n → R) {ρ : GlRep K q J} {ρ' : GlRep K q J'} {g : (J →₀ K) →ₗ[K] (J' →₀ K)}
    (hg : ∀ x v, g (ρ.op x v) = ρ'.op x (g v)) (u : J →₀ K) :
    g (wtOp K (rowWeight z ρ) u) = wtOp K (rowWeight z ρ') (g u) := by
  rw [wtOp_rowWeight, wtOp_rowWeight, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hg]

end RowWeight

/-! ### Projections to the summands -/

section Summands

variable {K : Type*} [Field K] {J F : Type*} [AddCommGroup F] [Module K F] {κ : Type*} {L : κ → Type*}

/-- A vector of `V ⊗ F` is zero if its images under the projections to all summands of `V` are zero. -/
private theorem eq_zero_of_map_sigmaProj (g : (J →₀ K) ≃ₗ[K] ((Σ k, L k) →₀ K)) {y : (J →₀ K) ⊗[K] F}
    (hy : ∀ k, TensorProduct.map (sigmaProj K L k ∘ₗ g.toLinearMap) LinearMap.id y = 0) : y = 0 := by
  have h1 : TensorProduct.map g.toLinearMap LinearMap.id y = 0 := eq_zero_of_tensorCoord fun ⟨k, j⟩ => by
    have h2 : ∀ y : (J →₀ K) ⊗[K] F, tensorCoord ⟨k, j⟩ (TensorProduct.map g.toLinearMap LinearMap.id y) =
        tensorCoord j (TensorProduct.map (sigmaProj K L k ∘ₗ g.toLinearMap) LinearMap.id y) := fun y => by
      induction y using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul u f => rfl
    rw [h2, hy, map_zero]
  have h3 : ∀ y : (J →₀ K) ⊗[K] F, TensorProduct.map g.symm.toLinearMap LinearMap.id
      (TensorProduct.map g.toLinearMap LinearMap.id y) = y := fun y => by
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u f => simp
  rw [← h3 y, h1, map_zero]

end Summands

/-! ### The letters `x_a` and `t_k` of one mode -/

section RowStep

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {R : Type u} [Fintype R]
  [DecidableEq R] {q : R → Parity} {z : Fin n → R} {ι : I → R} {J J' : Type*}

/-- **The step for the letters `x_a₍₋D₋₁₎` and `t_k₍₋D₋₁₎`.** Let `ρ` be a representation of `𝔤𝔩(M+n|L)` of
contravariant type `l`. Consider the equivariant maps of the weight `w` from `σ` to `ρ ⊗ F` that contain only the
letters `x_a₍₋ᵢ₎`, `t_k₍₋ᵢ₎` with `i ≤ D + 1` and `y_a₍₋ᵢ₎` with `i ≤ E`. The dimension of this space is at most a
finite sum over different Young diagrams `ν` such that `ν/l` is a horizontal strip. The summand of `ν` is the dimension
of the space of the equivariant maps of the weight `w - (D + 1)(|ν| - |l|)` from `σ` to `ρ_ν ⊗ F` that contain only the
letters `x_a₍₋ᵢ₎`, `t_k₍₋ᵢ₎` with `i ≤ D` and `y_a₍₋ᵢ₎` with `i ≤ E`. Here `ρ_ν` is a representation of contravariant
type `ν`. The basis of `σ` is finite, and the `n` indices `z i` are even. -/
theorem exists_rowStep [Finite J'] (h : Function.Bijective (Sum.elim z ι)) (hz : ∀ i, q (z i) = .even)
    {ρ : GlRep K q J} {l : YoungDiagram} (hρ : ρ.IsContravariant l) (σ : GlRep K (q ∘ ι) J') (w : ℤ) (D E : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (t : κ → YoungDiagram) (d : κ → ℕ) (X : ∀ k, GlRep K q (Fin (d k))),
      Function.Injective t ∧ (∀ k, IsHorizontalStrip l (t k)) ∧ (∀ k, (X k).IsContravariant (t k)) ∧
        Module.finrank K (lineMaps n (ρ.restrict (injective_of_elim h)) (rowWeight z ρ) σ w (D + 1) E) ≤
          ∑ k, Module.finrank K (lineMaps n ((X k).restrict (injective_of_elim h)) (rowWeight z (X k)) σ
            (w - ((D + 1) * ((t k).card - l.card) : ℕ)) D E) := by
  have : CharZero K := algebraRat.charZero K
  have := hρ.finite
  have hι := injective_of_elim h
  obtain ⟨C, c1, c2, c3, c4⟩ := exists_rowComponents (K := K) h hz D E
  choose T hT d X hX g hg using fun b => hρ.tensor_sym b
  -- the maps to the summands
  let Λ : ∀ x : (Σ b, {ν // ν ∈ T b}), (J →₀ K) ⊗[K] LineFree K n (q ∘ ι) →ₗ[K]
      (Fin (d x.1 x.2) →₀ K) ⊗[K] LineFree K n (q ∘ ι) := fun x =>
    TensorProduct.map (sigmaProj K (fun ν => Fin (d x.1 ν)) x.2 ∘ₗ (g x.1).toLinearMap) LinearMap.id ∘ₗ stepMap (C x.1)
  let G : ∀ x : (Σ b, {ν // ν ∈ T b}), ((J' →₀ K) →ₗ[K] (J →₀ K) ⊗[K] LineFree K n (q ∘ ι)) →ₗ[K]
      ((J' →₀ K) →ₗ[K] (Fin (d x.1 x.2) →₀ K) ⊗[K] LineFree K n (q ∘ ι)) := fun x => LinearMap.compRight K (Λ x)
  have hG : ∀ x f, G x f = Λ x ∘ₗ f := fun _ _ => rfl
  have h0 : ∀ f : (J' →₀ K) →ₗ[K] (J →₀ K) ⊗[K] LineFree K n (q ∘ ι), (∀ x, G x f = 0) → f = 0 := fun f hf =>
    LinearMap.ext fun u => (eq_zero_of_stepMap c1 fun b => eq_zero_of_map_sigmaProj (g b) fun ν =>
      LinearMap.congr_fun (hf ⟨b, ν⟩) u : f u = 0)
  obtain ⟨s, hs⟩ := exists_finset_injective (W := lineMaps n (ρ.restrict hι) (rowWeight z ρ) σ w (D + 1) E) G
    fun f _ hf => h0 f hf
  -- the number of the boxes of the strip
  have hb : ∀ x : (Σ b, {ν // ν ∈ T b}), (x.2 : YoungDiagram).card - l.card = x.1 := fun x => by
    rw [(hT x.1 x.2 x.2.2).2, Nat.add_sub_cancel_left]
  refine ⟨s, inferInstance, fun x => x.1.2, fun x => d x.1.1 x.1.2, fun x => X x.1.1 x.1.2, fun x y hxy => ?_,
    fun x => (hT _ _ x.1.2.2).1, fun x => hX _ _, finrank_le_sum (fun x : s => G x) (fun x f hf => ?_)
      fun f hf h0 => hs f hf fun x hx => h0 ⟨x, hx⟩⟩
  · obtain ⟨⟨b, ν, hν⟩, hx⟩ := x
    obtain ⟨⟨b', ν', hν'⟩, hy⟩ := y
    obtain rfl : ν = ν' := hxy
    obtain rfl : b = b' := (hb ⟨b, ν, hν⟩).symm.trans (hb ⟨b', ν, hν'⟩)
    rfl
  · obtain ⟨⟨b, ν⟩, hx⟩ := x
    rw [hG]
    dsimp only
    rw [hb ⟨b, ν⟩]
    -- the homomorphism to the summand
    have h1 : (ρ.tensor (sym K q b).twist).IsHom (X b ν) (sigmaProj K (fun ν => Fin (d b ν)) ν ∘ₗ (g b).toLinearMap) :=
      (isHom_sigmaProj (X b) ν).comp (hg b)
    have h2 : ((ρ.restrict hι).tensor ((sym K q b).twist.restrict hι)).IsHom ((X b ν).restrict hι)
        (sigmaProj K (fun ν => Fin (d b ν)) ν ∘ₗ (g b).toLinearMap) :=
      ⟨fun x v => h1.map_op (ι x.1, ι x.2) v, h1.map_sign⟩
    refine comp_mem_weightMaps (fun x t _ => ?_) (fun t _ => ?_) (fun t ht => ?_) hf
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, stepMap_lineOp _ (c2 b x), map_lineOp h2]
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, stepMap_lineEnergy (c3 b),
        map_lineEnergy (k₁ := rowWeight z (X b ν)) (c := ((D + 1) * b : ℕ))]
      intro u
      have h3 : ∀ u, wtOp K (fun x : J × SymIndex q b => rowWeight z ρ x.1 + (∑ i : Fin n,
          ((n : ℤ) - 1 - (i : ℕ)) * (x.2.1 (z i) : ℤ) + ((D + 1) * b : ℕ))) u =
            wtOp K (rowWeight z (ρ.tensor (sym K q b).twist)) u + ((((D + 1) * b : ℕ) : ℤ) : K) • u := fun u => by
        ext ⟨j, s⟩
        rw [wtOp_apply, Finsupp.add_apply, wtOp_apply, Finsupp.smul_apply, smul_eq_mul, ← add_mul, ← Int.cast_add]
        congr 2
        have h4 : ∀ i, (ρ.tensor (sym K q b).twist).wt (j, s) (z i) = ρ.wt j (z i) - s.1 (z i) := fun i => by
          change ρ.wt j (z i) + -(sym K q b).wt s (z i) = _
          rw [sym_wt, sub_eq_add_neg]
        dsimp only
        rw [rowWeight, rowWeight, ← add_assoc, ← Finset.sum_add_distrib]
        refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
        rw [h4]
        ring
      rw [h3, map_add, map_smul, map_wtOp_rowWeight z h1.map_op]
    · exact map_mem_tensorIn _ (fun f hf => hf) (stepMap_mem (c4 b) ht)

end RowStep

/-! ### From the first factor to the source -/

/-- A vector with the eigenvalue `w` for the sum of an operator and of the number `c`. -/
private theorem eq_smul_of_eq_add {K T : Type*} [Field K] [AddCommGroup T] [Module K T] {a b : T} {w c : ℤ}
    (h : (w : K) • b = a + (c : K) • b) : a = ((w - c : ℤ) : K) • b := by
  rw [Int.cast_sub, sub_smul, h, add_sub_cancel_right]

section Transpose

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {p : I → Parity} {J J' B F : Type*} [AddCommGroup F]
  [Module K F] (τ : GlRep K p J) (S : GlRep K p B)

/-- The component of a vector of `(τ ⊗ S) ⊗ F` that belongs to the basis vector `s` of `S`, with the sign
`(-1)^(|s||u|)` for a vector `u` of `τ`. -/
private def signComponent (s : B) : ((J × B) →₀ K) ⊗[K] F →ₗ[K] (J →₀ K) ⊗[K] F :=
  TensorProduct.map (τ.signOp (S.par s) ∘ₗ sliceL (Finsupp.lapply s)) LinearMap.id

/-- The components of a pure tensor. -/
private theorem signComponent_tmul (s : B) (v : J →₀ K) (t : B →₀ K) (f : F) :
    signComponent τ S s (pair v t ⊗ₜ[K] f) = t s • τ.signOp (S.par s) v ⊗ₜ[K] f := by
  rw [signComponent, TensorProduct.map_tmul, LinearMap.comp_apply, sliceL_pair, map_smul]
  rfl

/-- The coordinates of the components. -/
private theorem tensorCoord_signComponent (s : B) (j : J) (z : ((J × B) →₀ K) ⊗[K] F) :
    tensorCoord j (signComponent τ S s z) =
      Parity.koszulSign K (S.par s) (τ.par j) • tensorCoord (j, s) z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul u f =>
    rw [signComponent, TensorProduct.map_tmul, tensorCoord_tmul, tensorCoord_tmul, LinearMap.comp_apply, signOp_apply,
      sliceL_lapply, mul_smul]
    rfl

/-- A vector is zero if all its components are zero. -/
private theorem eq_zero_of_signComponent {z : ((J × B) →₀ K) ⊗[K] F} (h : ∀ s, signComponent τ S s z = 0) : z = 0 :=
  eq_zero_of_tensorCoord fun ⟨j, s⟩ => by
    have h1 := tensorCoord_signComponent τ S s j z
    rw [h s, map_zero] at h1
    have h2 := congrArg (Parity.koszulSign K (S.par s) (τ.par j) • ·) h1
    simp only [smul_zero, smul_smul, Parity.koszulSign_mul_self, one_smul] at h2
    exact h2.symm

/-- **The transposition of a factor.** For a linear map `f : σ → (τ ⊗ S) ⊗ F` this is the linear map `S^* ⊗ σ → τ ⊗ F`
that maps `s^* ⊗ u` to the component `s` of `f(u)`, with the sign of `signComponent`. -/
private def transposeMap : ((J' →₀ K) →ₗ[K] ((J × B) →₀ K) ⊗[K] F) →ₗ[K] ((B × J') →₀ K) →ₗ[K] (J →₀ K) ⊗[K] F :=
  (Finsupp.llift ((J →₀ K) ⊗[K] F) K K (B × J')).toLinearMap ∘ₗ LinearMap.pi fun x : B × J' =>
    signComponent τ S x.1 ∘ₗ LinearMap.applyₗ (Finsupp.single x.2 1)

variable {τ S}

/-- The value of the transposed map on `s^* ⊗ u`. -/
private theorem transposeMap_pair (f : (J' →₀ K) →ₗ[K] ((J × B) →₀ K) ⊗[K] F) (s : B) (a : K) (u : J' →₀ K) :
    transposeMap τ S f (pair (Finsupp.single s a) u) = a • signComponent τ S s (f u) := by
  have h1 : ∀ x : B × J', transposeMap τ S f (Finsupp.single x 1) =
      signComponent τ S x.1 (f (Finsupp.single x.2 1)) := fun x =>
    (Finsupp.linearCombination_single K 1 x).trans (one_smul K _)
  induction u using Finsupp.induction_linear with
  | zero => rw [pair_zero_right]; simp only [map_zero, smul_zero]
  | add u v hu hv => rw [pair_add_right]; simp only [map_add, hu, hv, smul_add]
  | single j c =>
    have h2 : Finsupp.single (s, j) (a * c) = (a * c) • Finsupp.single (s, j) (1 : K) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have h3 : Finsupp.single j c = c • Finsupp.single j (1 : K) := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [pair_single, h2, map_smul, h1, h3, map_smul, map_smul, mul_smul]

/-- A linear map is zero if the transposed map is zero. -/
private theorem eq_zero_of_transposeMap {f : (J' →₀ K) →ₗ[K] ((J × B) →₀ K) ⊗[K] F} (h : transposeMap τ S f = 0) :
    f = 0 :=
  LinearMap.ext fun u => (eq_zero_of_signComponent τ S fun s => by
    have h1 := transposeMap_pair (τ := τ) (S := S) f s 1 u
    rw [h, one_smul] at h1
    exact h1.symm : f u = 0)

end Transpose

section TransposeLine

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity} {J J' B : Type*}
  [Fintype B] {τ : GlRep K p J} {S : GlRep K p B}

/-- The components of the image of a vector under a matrix unit `E`: up to a sign the component `s` of `E z` is
`E` applied to the component `s` of `z`, plus the sum of the components `i` with the coefficients of `E` on `S`. -/
private theorem signComponent_lineOp (s : B) (x : I × I) (z : ((J × B) →₀ K) ⊗[K] LineFree K n p) :
    signComponent τ S s (lineOp n (τ.tensor S) x z) =
      Parity.koszulSign K (p x.1 + p x.2) (S.par s) • lineOp n τ x (signComponent τ S s z) +
        ∑ i, S.act x i s • signComponent τ S i z := by
  classical
  induction z using TensorProduct.inductionOn with
  | add y z hy hz =>
    simp only [map_add, hy, hz, smul_add, Finset.sum_add_distrib]
    abel
  | tmul w f =>
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw =>
      simp only [TensorProduct.add_tmul, map_add, hv, hw, smul_add, Finset.sum_add_distrib]
      abel
    | single ji c =>
      obtain ⟨j, i⟩ := ji
      have h1 : Finsupp.single (j, i) c = pair (Finsupp.single j c) (Finsupp.single i 1) := by
        rw [pair_single, mul_one]
      rw [h1]
      generalize Finsupp.single j c = v
      -- only the component `i` of the vector is not zero
      have h2 : ∑ i', S.act x i' s • signComponent τ S i' (pair v (Finsupp.single i (1 : K)) ⊗ₜ[K] f) =
          S.act x i s • τ.signOp (S.par i) v ⊗ₜ[K] f := by
        rw [Finset.sum_eq_single i]
        · rw [signComponent_tmul, Finsupp.single_eq_same, one_smul]
        · intro i' _ hi'
          rw [signComponent_tmul, Finsupp.single_eq_of_ne hi', zero_smul, smul_zero]
        · exact fun h => absurd (Finset.mem_univ i) h
      have h3 : S.act x i s • τ.signOp (S.par s) (τ.signOp (p x.1 + p x.2) v) ⊗ₜ[K] f =
          S.act x i s • τ.signOp (S.par i) v ⊗ₜ[K] f := by
        by_cases h4 : S.act x i s = 0
        · rw [h4, zero_smul, zero_smul]
        · rw [signOp_signOp, S.act_par x i s (Finsupp.mem_support_iff.mpr h4), Parity.add_comm, ← Parity.add_assoc,
            Parity.add_self, Parity.even_add]
      have h4 : S.op x (Finsupp.single i 1) s = S.act x i s := by rw [op_single, one_smul]
      rw [h2, lineOp_tmul, tensor_op, tensor_signOp, TensorProduct.add_tmul, map_add, map_add, signComponent_tmul,
        signComponent_tmul, signComponent_tmul, signComponent_tmul, h4, h3, signOp_apply, (lineOp n τ x).map_smul,
        lineOp_tmul, op_signOp, signOp_signOp, signOp_signOp, Parity.add_comm (S.par s)]
      simp only [← TensorProduct.smul_tmul', smul_add, smul_smul]
      have h5 := Parity.koszulSign_mul_self K (p x.1 + p x.2) (S.par s)
      have h6 : Parity.koszulSign K (p x.1 + p x.2) (S.par s) * (Finsupp.single i (1 : K) s *
          Parity.koszulSign K (S.par s) (p x.1 + p x.2)) = Finsupp.single i (1 : K) s := by
        rw [Parity.koszulSign_comm K (S.par s)]
        linear_combination Finsupp.single i (1 : K) s * h5
      rw [h6]
      exact add_right_comm _ _ _

omit [Fintype B] in
/-- The components of the image of a vector under the operator of the weight, if all basis vectors of `S` have the same
weight `c`. -/
private theorem signComponent_lineEnergy (k : J → ℤ) (c : ℤ) (s : B)
    (z : ((J × B) →₀ K) ⊗[K] LineFree K n p) :
    signComponent τ S s (lineEnergy n p (fun x : J × B => k x.1 + c) z) =
      lineEnergy n p k (signComponent τ S s z) + (c : K) • signComponent τ S s z :=
  map_lineEnergy (g := τ.signOp (S.par s) ∘ₗ sliceL (Finsupp.lapply s)) (k₁ := k) (c := c) (fun u => by
    ext j
    rw [LinearMap.comp_apply, LinearMap.comp_apply, signOp_apply, sliceL_lapply, wtOp_apply, Finsupp.add_apply,
      wtOp_apply, signOp_apply, sliceL_lapply, Finsupp.smul_apply, signOp_apply, sliceL_lapply, smul_eq_mul]
    push_cast
    ring) z

/-- **The transposed map commutes with `𝔤𝔩(M|L)`**, if the map commutes with `𝔤𝔩(M|L)`. -/
private theorem transposeMap_op {σ : GlRep K p J'} {f : (J' →₀ K) →ₗ[K] ((J × B) →₀ K) ⊗[K] LineFree K n p} {x : I × I}
    (hf : ∀ u, f (σ.op x u) = lineOp n (τ.tensor S) x (f u)) (v : B × J' →₀ K) :
    transposeMap τ S f ((S.dual.tensor σ).op x v) = lineOp n τ x (transposeMap τ S f v) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | single sj c =>
    obtain ⟨s, j⟩ := sj
    have h1 : Finsupp.single (s, j) c = pair (Finsupp.single s 1) (Finsupp.single j c) := by rw [pair_single, one_mul]
    rw [h1]
    generalize Finsupp.single j c = u
    have h2 : S.dual.op x (Finsupp.single s 1) =
        ∑ i, Finsupp.single i (-Parity.koszulSign K (p x.1 + p x.2) (S.par s) * S.act x i s) := by
      rw [op_single, one_smul]
      ext i
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i (fun i' _ h => Finsupp.single_eq_of_ne (Ne.symm h))
        (fun h => absurd (Finset.mem_univ i) h), Finsupp.single_eq_same]
      rfl
    have h3 : ∀ (g : B → B →₀ K) (u : J' →₀ K), pair (∑ i, g i) u = ∑ i, pair (g i) u := fun g u => by
      rw [pair, TensorProduct.sum_tmul, map_sum]
      rfl
    have h4 : S.dual.signOp (p x.1 + p x.2) (Finsupp.single s (1 : K)) =
        Finsupp.single s (Parity.koszulSign K (p x.1 + p x.2) (S.par s)) := by
      rw [signOp_single, mul_one]
      rfl
    rw [tensor_op, map_add, h2, h3, map_sum, h4, transposeMap_pair, transposeMap_pair, one_smul, hf,
      signComponent_lineOp, smul_add, smul_smul, Parity.koszulSign_mul_self, one_smul, Finset.smul_sum, add_comm,
      add_assoc, ← Finset.sum_add_distrib]
    refine (congrArg (_ + ·) (Finset.sum_eq_zero fun i _ => ?_)).trans (add_zero _)
    rw [transposeMap_pair]
    module

/-- **The transposition of equivariant maps.** Let `f` be an equivariant map of the weight `w` from `σ` to
`(τ ⊗ S) ⊗ F'`, where all basis vectors of `S` have the weight `c`. The transposed map is an equivariant map of the
weight `w - c` from `S^* ⊗ σ` to `τ ⊗ F'`. -/
private theorem transposeMap_mem {σ : GlRep K p J'} {k : J → ℤ} {c w : ℤ} {D E : ℕ}
    {f : (J' →₀ K) →ₗ[K] ((J × B) →₀ K) ⊗[K] LineFree K n p}
    (hf : f ∈ lineMaps n (τ.tensor S) (fun x : J × B => k x.1 + c) σ w D E) :
    transposeMap τ S f ∈ lineMaps n τ k (S.dual.tensor σ) (w - c) D E := by
  obtain ⟨h1, h2, h3⟩ := hf
  -- it is enough to consider the vectors `s^* ⊗ u`
  have key : ∀ (U : Submodule K ((J →₀ K) ⊗[K] LineFree K n p)), (∀ s u, signComponent τ S s (f u) ∈ U) →
      ∀ v, transposeMap τ S f v ∈ U := fun U hU v => by
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem U
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
    | single sj a =>
      obtain ⟨s, j⟩ := sj
      have h4 : Finsupp.single (s, j) a = pair (Finsupp.single s a) (Finsupp.single j 1) := by rw [pair_single, mul_one]
      rw [h4, transposeMap_pair]
      exact U.smul_mem a (hU s _)
  refine ⟨fun x => transposeMap_op (h1 x), fun v => ?_, key _ fun s u => map_mem_tensorIn _ (fun f hf => hf) (h3 u)⟩
  have h4 := key (LinearMap.eqLocus (lineEnergy n p k) (((w - c : ℤ) : K) • LinearMap.id)) (fun s u => ?_) v
  · exact h4
  · have h5 : lineEnergy n p (fun x : J × B => k x.1 + c) (f u) = (w : K) • f u := h2 u
    have h6 := signComponent_lineEnergy (τ := τ) (S := S) k c s (f u)
    rw [h5, map_smul] at h6
    exact eq_smul_of_eq_add (T := (J →₀ K) ⊗[K] LineFree K n p) h6

end TransposeLine

/-! ### The letters `y_a` of one mode -/

section ColStep

variable {K : Type*} [Field K] {I : Type u} [Fintype I] [DecidableEq I] {p : I → Parity} {J J' : Type*}

omit [DecidableEq I] in
/-- There are no monomials of degree `b`, if the diagram with one row of `b` boxes does not belong to the hook. -/
private theorem isEmpty_symIndex {b : ℕ} (h : ¬InHook p (rowDiagram b)) : IsEmpty (SymIndex p b) := by
  classical
  rw [InHook, not_not, mem_rowDiagram] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun m => ?_⟩
  -- all variables are odd, and there are fewer than `b` of them
  have h3 : ∀ i, p i = .odd := fun i => by
    cases h4 : p i
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h4⟩) (Finset.card_eq_zero.mp h1 ▸ Finset.notMem_empty i)
    · rfl
  have h4 : oddCount p = Fintype.card I :=
    congrArg Finset.card (Finset.filter_true_of_mem fun i _ => h3 i)
  have h5 : ∑ i, m.1 i ≤ ∑ _i : I, 1 := Finset.sum_le_sum fun i _ => m.2.1 i (h3 i)
  rw [m.2.2, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, ← h4] at h5
  omega

/-- **The Pieri rule for the dual of a symmetric power.** Let `σ` be a representation of contravariant type `m`. The
tensor product of the dual of `Sym^b(V)` with `σ` is a direct sum of representations of contravariant types `s`, without
repetition, where every `s` arises from `m` by adding a horizontal strip with `b` boxes. -/
private theorem exists_dual_sym_tensor [CharZero K] {σ : GlRep K p J'} {m : YoungDiagram} (hσ : σ.IsContravariant m)
    (b : ℕ) [Fintype (SymIndex p b)] :
    ∃ T : Finset YoungDiagram, (∀ s ∈ T, IsHorizontalStrip m s ∧ s.card = m.card + b) ∧
      ((sym K p b).dual.tensor σ).IsSumContravariant fun s : T => (s : YoungDiagram) := by
  by_cases h : InHook p (rowDiagram b)
  · obtain ⟨T, h1, h2⟩ := hσ.tensor_row (isCovariant_sym (K := K) h).dual
    exact ⟨T, h1, h2.of_equivalent (tensor_comm _ _)⟩
  · -- both sides are zero
    have := isEmpty_symIndex h
    refine ⟨∅, fun s hs => absurd hs (Finset.notMem_empty s), fun _ => 0,
      fun s => absurd s.2 (Finset.notMem_empty _), fun s => absurd s.2 (Finset.notMem_empty _), ?_⟩
    have : IsEmpty (Σ _ : {s : YoungDiagram // s ∈ (∅ : Finset YoungDiagram)}, Fin 0) := ⟨fun x => x.2.elim0⟩
    exact ⟨LinearEquiv.ofSubsingleton _ _, fun x v => Subsingleton.elim _ _, fun v => Subsingleton.elim _ _⟩

variable [Algebra ℚ K] {n : ℕ}

/-- **The step for the letters `y_a₍₋E₋₁₎`.** Let `σ` be a representation of `𝔤𝔩(M|L)` of contravariant type `m`.
Consider the equivariant maps of the weight `w` from `σ` to `τ ⊗ F` that contain only the letters `x_a₍₋ᵢ₎`, `t_k₍₋ᵢ₎`
with `i ≤ D` and `y_a₍₋ᵢ₎` with `i ≤ E + 1`. The dimension of this space is at most a finite sum over different Young
diagrams `ν` such that `ν/m` is a horizontal strip. The summand of `ν` is the dimension of the space of the equivariant
maps of the weight `w - (n + E)(|ν| - |m|)` from `σ_ν` to `τ ⊗ F` that contain only the letters `x_a₍₋ᵢ₎`, `t_k₍₋ᵢ₎`
with `i ≤ D` and `y_a₍₋ᵢ₎` with `i ≤ E`. Here `σ_ν` is a representation of contravariant type `ν`. The basis of `τ` is
finite. -/
theorem exists_colStep [Finite J] (τ : GlRep K p J) (k : J → ℤ) {σ : GlRep K p J'} {m : YoungDiagram}
    (hσ : σ.IsContravariant m) (w : ℤ) (D E : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (t : κ → YoungDiagram) (d : κ → ℕ) (Y : ∀ i, GlRep K p (Fin (d i))),
      Function.Injective t ∧ (∀ i, IsHorizontalStrip m (t i)) ∧ (∀ i, (Y i).IsContravariant (t i)) ∧
        Module.finrank K (lineMaps n τ k σ w D (E + 1)) ≤
          ∑ i, Module.finrank K (lineMaps n τ k (Y i) (w - ((n + E) * ((t i).card - m.card) : ℕ)) D E) := by
  have : CharZero K := algebraRat.charZero K
  have := hσ.finite
  have := fun b => Fintype.ofFinite (SymIndex p b)
  obtain ⟨C, c1, c2, c3, c4⟩ := exists_colComponents (K := K) n p D E
  choose T hT d Y hY g hg using fun b => exists_dual_sym_tensor hσ b
  -- the maps for the summands
  let e : ∀ x : (Σ b, {ν // ν ∈ T b}), (Fin (d x.1 x.2) →₀ K) →ₗ[K] (SymIndex p x.1 × J' →₀ K) := fun x =>
    (g x.1).symm.toLinearMap ∘ₗ sigmaIncl K (fun ν => Fin (d x.1 ν)) x.2
  let G : ∀ x : (Σ b, {ν // ν ∈ T b}), ((J' →₀ K) →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p) →ₗ[K]
      ((Fin (d x.1 x.2) →₀ K) →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p) := fun x =>
    LinearMap.lcomp K _ (e x) ∘ₗ transposeMap τ (sym K p x.1) ∘ₗ LinearMap.compRight K (stepMap (C x.1))
  have hG : ∀ x f, G x f = transposeMap τ (sym K p x.1) (stepMap (C x.1) ∘ₗ f) ∘ₗ e x := fun _ _ => rfl
  have h0 : ∀ f : (J' →₀ K) →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p, (∀ x, G x f = 0) → f = 0 := fun f hf => by
    refine LinearMap.ext fun u => (eq_zero_of_stepMap c1 fun b => ?_ : f u = 0)
    have h1 : transposeMap τ (sym K p b) (stepMap (C b) ∘ₗ f) ∘ₗ (g b).symm.toLinearMap = 0 :=
      linearMap_ext_sigma (M := (J →₀ K) ⊗[K] LineFree K n p) fun ν v => LinearMap.congr_fun (hf ⟨b, ν⟩) v
    have h2 : transposeMap τ (sym K p b) (stepMap (C b) ∘ₗ f) = 0 := LinearMap.ext fun v => by
      have h3 := LinearMap.congr_fun h1 (g b v)
      rwa [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h3
    exact LinearMap.congr_fun (eq_zero_of_transposeMap h2) u
  obtain ⟨s, hs⟩ := exists_finset_injective (W := lineMaps n τ k σ w D (E + 1)) G fun f _ hf => h0 f hf
  -- the number of the boxes of the strip
  have hb : ∀ x : (Σ b, {ν // ν ∈ T b}), (x.2 : YoungDiagram).card - m.card = x.1 := fun x => by
    rw [(hT x.1 x.2 x.2.2).2, Nat.add_sub_cancel_left]
  refine ⟨s, inferInstance, fun x => x.1.2, fun x => d x.1.1 x.1.2, fun x => Y x.1.1 x.1.2, fun x y hxy => ?_,
    fun x => (hT _ _ x.1.2.2).1, fun x => hY _ _, finrank_le_sum (fun x : s => G x) (fun x f hf => ?_)
      fun f hf h0 => hs f hf fun x hx => h0 ⟨x, hx⟩⟩
  · obtain ⟨⟨b, ν, hν⟩, hx⟩ := x
    obtain ⟨⟨b', ν', hν'⟩, hy⟩ := y
    obtain rfl : ν = ν' := hxy
    obtain rfl : b = b' := (hb ⟨b, ν, hν⟩).symm.trans (hb ⟨b', ν, hν'⟩)
    rfl
  · obtain ⟨⟨b, ν⟩, hx⟩ := x
    rw [hG]
    dsimp only
    rw [hb ⟨b, ν⟩]
    have h1 : (Y b ν).IsHom ((sym K p b).dual.tensor σ) (e ⟨b, ν⟩) := (hg b).symm.comp (isHom_sigmaIncl (Y b) ν)
    refine comp_mem_weightMaps' h1.map_op (transposeMap_mem (c := ((n + E) * b : ℕ)) ?_)
    have h2 := comp_mem_weightMaps (g := stepMap (C b)) (c := 0) (O' := lineOp n (τ.tensor (sym K p b)))
      (E' := lineEnergy n p fun x : J × SymIndex p b => k x.1 + ((n + E) * b : ℕ))
      (P' := tensorIn _ (letterSpan (commOPE K (linePar n p)) (lineModes I n D E)))
      (fun x t _ => stepMap_lineOp τ (c2 b x) t) (fun t _ => ?_) (fun t ht => stepMap_mem (c4 b) ht) hf
    · rwa [sub_zero] at h2
    · rw [stepMap_lineEnergy (c3 b), Int.cast_zero, zero_smul, add_zero]

end ColStep

end W1Infinity.BRST
