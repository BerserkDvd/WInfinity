module

public import W1Infinity.BRST.LineOperators.LeadingTerms.LineNonvanishing
public import W1Infinity.BRST.SpectralFlow.Count.LetterProducts
public import W1Infinity.BRST.SpectralFlow.Count.RowCount

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Equivariant maps for a flow that are not zero

Let `ρ` be a representation of `𝔤𝔩(M+n|L)` of contravariant type `l`, let `σ` be a representation of `𝔤𝔩(M|L)` of
contravariant type `m`, and let `g_0 ≤ ⋯ ≤ g_{n-1}` be a flow (`IsFlow p q g`) with the gaps `γ_s = g_s + s`. Let
`α = g_q`. This file shows that the space of the equivariant maps from `σ ⊗ (-α · str)` to `ρ ⊗ F` is not zero, where
`F` consists of the polynomials in the letters for the line spaces with the flow (`flowModes`).

* `exists_flowMaps_ne_bot`: **for some weight `w` there is an equivariant map of the weight `w` that is not zero.**
* `fillMap`: the linear map from the algebra of all letters `t_s₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎`, `i ≥ 1`, to itself that is
  described below. It is injective (`fillMap_injective`), its values are polynomials in the letters `flowModes`
  (`fillMap_mem`), and it commutes with `𝔤𝔩(M|L)` up to a multiple of the supertrace (`lineDer_fillMap`).
* `lineDer_filled`: **the product of all letters `y_a₍₋ₖ₎`, `a ∈ I`, `1 ≤ k ≤ α`, for odd indices `a`.** The matrix unit
  `E_ab` multiplies it by the number `α δ_ab`.
* `exists_weightMaps_ne_bot`: if an equivariant map is not zero, then one of its components of a definite weight is not
  zero. This uses that the operator of the weight commutes with `𝔤𝔩(M|L)` (`modeEnergy_lineOp`), and that the products
  of basis vectors and monomials are eigenvectors (`modeEnergy_letterSpan`).

*Proof.* By `exists_hook_family` there is an equivariant map from `σ` to `ρ ⊗ F₀` that is not zero, where `F₀` is the
algebra of all letters. Let `N` be a number with `γ_s ≤ N` for all `s`. Replace the letters `t_s₍₋ᵢ₎` by
`t_s₍₋₍N-γ_s+i₎₎`, the letters `x_a₍₋ᵢ₎` by `x_a₍₋₍N+i+1₎₎`, and the letters `y_a₍₋ᵢ₎` by `y_a₍₋₍i+α₎₎`. These are
different letters of `flowModes`, because the numbers `N + i` are larger than all gaps, and they do not contain the
letters `y_a₍₋ₖ₎` with `k ≤ α`. If `α > 0`, then all indices of `𝔤𝔩(M|L)` are odd. Multiply the result by the product of
all letters `y_a₍₋ₖ₎` with `k ≤ α`. The product is not zero, because these letters are different from each other and
from all other letters. The matrix unit `E_ab` acts on this product as the number `α δ_ab = -α str(E_ab)`, so the new
map is an equivariant map from `σ ⊗ (-α · str)`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

/-! ### Components of a definite weight -/

section Weights

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity} {J J' : Type*}

omit [Algebra ℚ K] in
/-- **Components of a definite weight.** Let the operator `E` on the space `T` commute with the operators `O x`, let it
preserve the subspace `P`, and let every vector of `P` be a sum of eigenvectors of `E` with integral eigenvalues. Let
the field have characteristic zero, and let the basis of `σ` be finite. If there is an equivariant map from `σ` to `P`
that is not zero, then for some integer `w` there is an equivariant map of the weight `w` that is not zero. -/
theorem exists_weightMaps_ne_bot [CharZero K] {T : Type*} [AddCommGroup T] [Module K T] [Finite J']
    {O : I × I → Module.End K T} {E : Module.End K T} {P : Submodule K T} {σ : GlRep K p J'}
    (hO : ∀ x t, E (O x t) = O x (E t)) (hE : ∀ t ∈ P, E t ∈ P) (hP : P ≤ ⨆ w : ℤ, Module.End.eigenspace E (w : K))
    {Φ : J' → T} (h1 : Φ ∈ equivariantFamilies O σ) (h2 : ∀ j, Φ j ∈ P) (h0 : Φ ≠ 0) :
    ∃ w : ℤ, weightMaps O E P σ w ≠ ⊥ := by
  by_contra! h
  let S : Submodule K (J' → T) := equivariantFamilies O σ ⊓ Submodule.pi Set.univ fun _ => P
  have h3 : S ≤ ⨆ w : ℤ, S ⊓ Submodule.pi Set.univ fun _ => Module.End.eigenspace E (w : K) :=
    le_iSup_eigenfamilies (fun Φ hΦ j => hP (hΦ.2 j trivial)) fun Φ hΦ =>
      ⟨fun x j => ?_, fun j _ => hE _ (hΦ.2 j trivial)⟩
  · refine h0 ((Submodule.mem_bot K).mp ((h3.trans (iSup_le fun w Ψ hΨ => ?_)) (⟨h1, fun j _ => h2 j⟩ : Φ ∈ S)))
    have h4 : Finsupp.linearCombination K Ψ ∈ weightMaps O E P σ w := by
      obtain ⟨h5, h6, -⟩ := mem_weightFamilies_iff.mp (⟨hΨ.1.1, fun j => Module.End.mem_eigenspace_iff.mp
        (hΨ.2 j trivial)⟩ : Ψ ∈ weightFamilies O E σ w)
      refine ⟨h5, h6, fun u => ?_⟩
      rw [Finsupp.linearCombination_apply]
      exact Submodule.finsuppSum_mem _ _ _ _ fun j _ => P.smul_mem _ (hΨ.1.2 j trivial)
    rw [h w, Submodule.mem_bot] at h4
    refine (Submodule.mem_bot K).mpr (funext fun j => ?_)
    have h5 := LinearMap.congr_fun h4 (Finsupp.single j 1)
    rwa [Finsupp.linearCombination_single, one_smul] at h5
  · change O x (E (Φ j)) = Finsupp.linearCombination K (fun j => E (Φ j)) _
    rw [← hO, hΦ.1 x j, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
    exact Finsupp.sum_congr fun i _ => map_smul _ _ _

variable {δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ}

omit [DecidableEq I] in
/-- The operator of the weight preserves the polynomials in given letters, and it is diagonalizable with integral
eigenvalues. -/
theorem modeEnergy_letterSpan (k : J → ℤ) (P : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)) :
    (∀ z ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) P), modeEnergy n p δ k z ∈
      tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) P)) ∧
        tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) P) ≤
          ⨆ w : ℤ, Module.End.eigenspace (M := (J →₀ K) ⊗[K] LineFree K n p) (modeEnergy n p δ k) (w : K) := by
  -- the products of a basis vector and a monomial are eigenvectors
  have h1 : ∀ j (l : List ((Fin n ⊕ (I ⊕ I)) × ℤ)), modeEnergy n p δ k (Finsupp.single j 1 ⊗ₜ Voa.word _ l) =
      ((k j + wordDeg δ l : ℤ) : K) • (Finsupp.single j (1 : K) ⊗ₜ[K] Voa.word (commOPE K (linePar n p)) l) := by
    intro j l
    have h2 : wtOp K k (Finsupp.single j 1) = (k j : K) • Finsupp.single j 1 := by
      rw [wtOp, Finsupp.linearCombination_single, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [modeEnergy_tmul, h2, degOp_word, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← add_smul,
      Int.cast_add]
  have h2 : ∀ S : Submodule K ((J →₀ K) ⊗[K] LineFree K n p), (∀ j (l : List ((Fin n ⊕ (I ⊕ I)) × ℤ)),
      (∀ x ∈ l, x ∈ P) → Finsupp.single j (1 : K) ⊗ₜ[K] Voa.word (commOPE K (linePar n p)) l ∈ S) →
        tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) P) ≤ S := fun S hS => by
    refine tensorIn_le fun u f hf => ?_
    refine (Submodule.span_le (p := S.comap (TensorProduct.mk K _ _ u))).mpr ?_ hf
    rintro _ ⟨l, hl, rfl⟩
    change u ⊗ₜ _ ∈ S
    induction u using Finsupp.induction_linear with
    | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
    | add u v hu hv => rw [TensorProduct.add_tmul]; exact add_mem hu hv
    | single j c =>
      have h3 : Finsupp.single j c = c • Finsupp.single j (1 : K) := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h3, ← TensorProduct.smul_tmul']
      exact S.smul_mem c (hS j l hl)
  refine ⟨fun z hz => ?_, h2 _ fun j l hl => ?_⟩
  · refine h2 ((tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) P)).comap (modeEnergy n p δ k))
      (fun j l hl => ?_) hz
    rw [Submodule.mem_comap, h1]
    exact Submodule.smul_mem _ _ (tmul_mem_tensorIn _ (Submodule.subset_span ⟨l, hl, rfl⟩))
  · exact Submodule.mem_iSup_of_mem _ (Module.End.mem_eigenspace_iff.mpr (h1 j l))

end Weights

/-! ### The multiplication by all letters `y_a` with small modes -/

section Filled

variable (K : Type*) [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] {n : ℕ} (p : I → Parity) (α : ℕ)

variable (I n) in
/-- The list of the letters `y_a₍₋ₖ₎` with `a ∈ I` and `1 ≤ k ≤ α`. -/
def filledLetters : List ((Fin n ⊕ (I ⊕ I)) × ℤ) :=
  ((Finset.univ : Finset I) ×ˢ Finset.range α).toList.map fun x => (.inr (.inr x.1), -((x.2 : ℤ) + 1))

variable {α} in
/-- The letters of the list. -/
theorem mem_filledLetters {x : (Fin n ⊕ (I ⊕ I)) × ℤ} :
    x ∈ filledLetters I n α ↔ (∃ a, x.1 = .inr (.inr a)) ∧ -(α : ℤ) ≤ x.2 ∧ x.2 < 0 := by
  rw [filledLetters, List.mem_map]
  constructor
  · rintro ⟨⟨a, k⟩, h, rfl⟩
    have h1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_toList.mp h)).2
    dsimp only at h1
    exact ⟨⟨a, rfl⟩, by dsimp only; omega, by dsimp only; omega⟩
  · obtain ⟨x, m⟩ := x
    rintro ⟨⟨a, rfl⟩, h1, h2⟩
    dsimp only at h1 h2
    refine ⟨(a, (-m - 1).toNat), Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ a, ?_⟩), ?_⟩
    · rw [Finset.mem_range]
      dsimp only
      omega
    · refine Prod.ext rfl ?_
      dsimp only
      omega

/-- The letters of the list are different. -/
theorem nodup_filledLetters : (filledLetters I n α).Nodup := by
  refine (Finset.nodup_toList _).map fun x y h => ?_
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
  refine Prod.ext (Sum.inr_injective (Sum.inr_injective h1)) ?_
  dsimp only at h2
  omega

variable {K p α} in
/-- **The matrix units and the product of all letters `y_a₍₋ₖ₎` with `k ≤ α`.** Let all indices be odd, or let `α = 0`.
The commutator of `E_ab` with the multiplication by the product of these letters is `α δ_ab` times this multiplication.
-/
theorem lineDer_filled [DecidableEq I] (hodd : 0 < α → ∀ a, p a = Parity.odd) (x : I × I) (v : LineFree K n p) :
    lineDer K n p x (mulLetters K (linePar n p) (filledLetters I n α) v) =
      mulLetters K (linePar n p) (filledLetters I n α) (lineDer K n p x v) +
        (if x.1 = x.2 then (α : K) else 0) • mulLetters K (linePar n p) (filledLetters I n α) v := by
  have : CharZero K := algebraRat.charZero K
  have h0 : ∀ y ∈ filledLetters I n α, ∀ a, p a = Parity.odd := fun y hy => hodd (by
    have := (mem_filledLetters.mp hy).2
    omega)
  have h1 := derivation_mulLetters (K := K) (par := linePar n p) (D := lineDer K n p x) (A := lineAct K n p x)
    (l := filledLetters I n α) (fun y hy => ?_) (fun y hy v => ?_) (fun y hy b hb => ?_) v
  · refine h1.trans ?_
    congr 2
    -- the trace of the matrix unit on the span of the letters
    rw [filledLetters, List.map_map, Finset.sum_map_toList, Finset.sum_product]
    have h2 : ∀ a : I, lineAct K n p x (.inr (.inr a)) (.inr (.inr a)) =
        if x.1 = x.2 then (if x.2 = a then (1 : K) else 0) else 0 := fun a => by
      change (if x.2 = a then Finsupp.single (Sum.inr (Sum.inr x.1)) 1 else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)) _ = _
      by_cases h3 : x.2 = a
      · subst h3
        rw [ite_eq_left rfl, ite_eq_left rfl, Finsupp.single_apply]
        exact ite_congr (propext ⟨fun h => Sum.inr_injective (Sum.inr_injective h), fun h => by rw [h]⟩)
          (fun _ => rfl) fun _ => rfl
      · rw [ite_eq_right h3, ite_eq_right h3, ite_self]
        rfl
    have h3 : ∀ a : I, ∑ k ∈ Finset.range α, ((fun y : (Fin n ⊕ (I ⊕ I)) × ℤ => lineAct K n p x y.1 y.1) ∘
        fun y : I × ℕ => (Sum.inr (Sum.inr y.1), -((y.2 : ℤ) + 1))) (a, k) =
          if x.1 = x.2 then (if x.2 = a then (α : K) else 0) else 0 := fun a => by
      refine (Finset.sum_congr rfl fun k _ => h2 a).trans ?_
      rw [Finset.sum_const, Finset.card_range]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun a _ => h3 a]
    split_ifs
    · rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    · rw [Finset.sum_const_zero]
  · obtain ⟨⟨a, ha⟩, -⟩ := mem_filledLetters.mp hy
    rw [ha]
    exact h0 y hy a
  · obtain ⟨⟨a, ha⟩, -⟩ := mem_filledLetters.mp hy
    rw [lineDer_op, h0 y hy, h0 y hy, Parity.add_self, Parity.koszulSign_even_left, one_smul]
  · obtain ⟨⟨a, ha⟩, h2⟩ := mem_filledLetters.mp hy
    rw [ha] at hb
    change b ∈ (if x.2 = a then Finsupp.single (Sum.inr (Sum.inr x.1)) 1 else (0 : _ →₀ K)).support at hb
    split_ifs at hb
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hb)]
      exact mem_filledLetters.mpr ⟨⟨x.1, rfl⟩, h2⟩
    · exact absurd hb (Finset.notMem_empty _)

end Filled

/-! ### The equivariant maps for a flow -/

namespace Hook

universe u

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type u} [Fintype I] [DecidableEq I] {J J' : Type*} {n : ℕ}
  {p : I → Parity} {q : Fin n} {g : Fin n → ℕ}

omit [Fintype I] [Algebra ℚ K] in
/-- The matrix units of `𝔤𝔩(M|L)` preserve the weights of the basis vectors of `ρ`, which are combinations of the
weights for the rows of the block. -/
theorem wtOp_flowBlockWeight_op (ρ : GlRep K (rowParity (n := n) p) J) (x : I × I) (u : J →₀ K) :
    wtOp K (flowBlockWeight g ρ) ((innerRep ρ).op x u) = (innerRep ρ).op x (wtOp K (flowBlockWeight g ρ) u) := by
  have h1 : ∀ u, wtOp K (flowBlockWeight g ρ) u = ∑ i : Fin n, (((g i : ℤ) + i : ℤ) : K) • ρ.op (.inl i, .inl i) u :=
    fun u => by
      ext j
      rw [wtOp_apply, Finsupp.finsetSum_apply, flowBlockWeight, Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.smul_apply, op_diag_apply, smul_eq_mul]
      push_cast
      ring
  rw [h1, h1, map_sum, innerRep_op]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : glSign K (rowParity (n := n) p) (.inl i, .inl i) (.inr x.1, .inr x.2) = 1 := Parity.koszulSign_even_left K _
  rw [map_smul, ρ.op_op, h2, one_smul, ite_eq_right (by simp), ite_eq_right (by simp), smul_zero, sub_zero, add_zero]

variable (K p g) in
/-- **The map from the polynomials in all letters to the polynomials in the letters for a flow.** For a number `N`,
which should be at least as large as all gaps `γ_s`, this linear map replaces the letters `t_s₍₋ᵢ₎` by
`t_s₍₋₍N-γ_s+i₎₎`, `x_a₍₋ᵢ₎` by `x_a₍₋₍N+i+1₎₎`, and `y_a₍₋ᵢ₎` by `y_a₍₋₍i+α₎₎`, and it multiplies the result by all
letters `y_a₍₋ₖ₎` with `1 ≤ k ≤ α`. -/
def fillMap (N α : ℕ) : LineFree K n p →ₗ[K] LineFree K n p :=
  mulLetters K (linePar n p) (filledLetters I n α) ∘ₗ
    lineShift K p id (fun s m => m - (N - gap g s)) (fun m => m - (N + 1)) fun m => m - α

variable (hg : IsFlow p q g) {N : ℕ} (hN : ∀ s, gap g s ≤ N)
include hg

/-- **The matrix units and the map `fillMap`**: for `α = g_q` the matrix unit `E_ab` commutes with this map up to the
number `α δ_ab`. -/
theorem lineDer_fillMap (x : I × I) (f : LineFree K n p) : lineDer K n p x (fillMap K p g N (g q) f) =
    fillMap K p g N (g q) (lineDer K n p x f) + (if x.1 = x.2 then (g q : K) else 0) • fillMap K p g N (g q) f := by
  rw [fillMap, LinearMap.comp_apply, LinearMap.comp_apply, lineDer_filled hg.odd, lineShift_lineDer]

include hN

omit [DecidableEq I] hg in
/-- **The map `fillMap` is injective**, if `N` is at least as large as all gaps. -/
theorem fillMap_injective (α : ℕ) : Function.Injective (fillMap K p g N α) := by
  classical
  refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
  -- different letters are replaced by different letters
  obtain ⟨Λ, hΛ⟩ := exists_leftInverse_letterShift (K := K) (par := linePar n p) (par' := linePar n p)
    (lineLetter id) (lineMode (fun s m => m - (N - gap g s)) (fun m => m - (N + 1)) fun m => m - α)
    (linePar_lineLetter p id) (P := {x | x.2 < 0}) (fun x hx => hx) (fun x hx => by
      obtain ⟨s | a | a, m⟩ := x
      · have h1 := hN s
        have h2 : m < 0 := hx
        change m - (N - gap g s : ℤ) < 0
        omega
      · have h2 : m < 0 := hx
        change m - (N + 1 : ℤ) < 0
        omega
      · have h2 : m < 0 := hx
        change m - (α : ℤ) < 0
        omega) (by
      rintro ⟨s | a | a, m⟩ - ⟨s' | a' | a', m'⟩ - h
      all_goals obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      · obtain rfl : s = s' := Sum.inl_injective h1
        exact Prod.ext rfl (sub_left_injective h2)
      · exact absurd h1 Sum.inl_ne_inr
      · exact absurd h1 Sum.inl_ne_inr
      · exact absurd h1 Sum.inr_ne_inl
      · exact Prod.ext h1 (sub_left_injective h2)
      · exact absurd (Sum.inr_injective h1) Sum.inl_ne_inr
      · exact absurd h1 Sum.inr_ne_inl
      · exact absurd (Sum.inr_injective h1) Sum.inr_ne_inl
      · exact Prod.ext h1 (sub_left_injective h2))
  have hf' : f ∈ letterSpan (commOPE K (linePar n p)) {x | x.2 < 0} := by
    have h1 : letterSpan (commOPE K (linePar n p)) {x | x.2 < 0} = ⊤ := Voa.span_word _
    rw [h1]
    exact Submodule.mem_top
  have h2 : lineShift K p id (fun s m => m - (N - gap g s)) (fun m => m - (N + 1)) (fun m => m - α) f = 0 := by
    refine eq_zero_of_mulLetters (nodup_filledLetters (I := I) (n := n) α) (fun x hx => (mem_filledLetters.mp hx).2.2)
      (fun x hx => ?_) hf
    -- the new letters `y_a` have modes `≤ -α - 1`
    obtain ⟨⟨a, ha⟩, h1, -⟩ := mem_filledLetters.mp hx
    obtain ⟨hD0, hD⟩ := (exists_letterDeriv (R := K) (par := linePar n p) x.1 x.2).choose_spec
    generalize (exists_letterDeriv (R := K) (par := linePar n p) x.1 x.2).choose = D at hD0 hD ⊢
    refine Voa.linearMap_ext (f := D ∘ₗ lineShift K p id (fun s m => m - (N - gap g s)) (fun m => m - (N + 1))
      fun m => m - α) (g := 0) ?_ (fun b m v hm hv => ?_) f
    · rw [LinearMap.comp_apply, lineShift, letterShift_vac, hD0]
      rfl
    · rw [LinearMap.comp_apply] at hv ⊢
      rw [LinearMap.zero_apply] at hv ⊢
      rw [lineShift, letterShift_op _ _ _ b hm]
      rw [lineShift] at hv
      set m' := lineMode (fun s m => m - (N - gap g s : ℤ)) (fun m => m - (N + 1 : ℤ)) (fun m => m - α) b m with hm'
      by_cases h3 : m' < 0
      · rw [hD _ _ _ h3, hv, map_zero, smul_zero, add_zero]
        refine ite_eq_right fun h4 => ?_
        rcases b with s | c | c
        · exact absurd (h4.1.trans ha) Sum.inl_ne_inr
        · exact absurd (Sum.inr_injective (h4.1.trans ha)) Sum.inl_ne_inr
        · have h5 : m - α = x.2 := h4.2
          omega
      · rw [op_nonneg_eq_zero _ (not_lt.mp h3), map_zero]
  rw [← hΛ f hf']
  exact (congrArg Λ h2).trans (map_zero Λ)

omit [DecidableEq I] hg in
/-- **The values of the map `fillMap`** are polynomials in the letters for the line spaces with the flow, if `α = g_q`
and if `N` is at least as large as all gaps. -/
theorem fillMap_mem (f : LineFree K n p) :
    fillMap K p g N (g q) f ∈ letterSpan (commOPE K (linePar n p)) (flowModes I g q) := by
  have h1 : ∀ l : List ((Fin n ⊕ (I ⊕ I)) × ℤ), (∀ x ∈ l, x ∈ flowModes I g q) →
      ∀ v ∈ letterSpan (commOPE K (linePar n p)) (flowModes I g q),
        mulLetters K (linePar n p) l v ∈ letterSpan (commOPE K (linePar n p)) (flowModes I g q) := fun l => by
    induction l with
    | nil => exact fun _ v hv => hv
    | cons x l ih =>
      intro hl v hv
      obtain ⟨h2, h3⟩ := List.forall_mem_cons.mp hl
      rw [mulLetters_cons]
      exact op_mem_letterSpan h2 (ih h3 v hv)
  refine h1 _ (fun x hx => ?_) _ (letterShift_mem (P := {x | x.2 < 0}) _ _ _ (fun x hx => hx) (fun x hx _ => ?_) ?_)
  · obtain ⟨⟨a, ha⟩, -, h2⟩ := mem_filledLetters.mp hx
    obtain ⟨x, m⟩ := x
    obtain rfl : x = .inr (.inr a) := ha
    exact ⟨h2, trivial⟩
  · obtain ⟨s | a | a, m⟩ := x
    · have h2 : m < 0 := hx
      have h3 := hN s
      refine ⟨by change m - (N - gap g s : ℤ) < 0; omega, fun r hr => ?_⟩
      have h4 := hN r
      have h5 : (g s + s : ℤ) - (m - (N - gap g s)) = g r + r := hr
      rw [gap] at h3 h5 h4
      push_cast at h5
      omega
    · have h2 : m < 0 := hx
      refine ⟨by change m - (N + 1 : ℤ) < 0; omega, ?_, fun r hr => ?_⟩
      · change (g q + q : ℤ) < -(m - (N + 1)) - 1
        have h3 := hN q
        rw [gap] at h3
        omega
      · have h3 := hN r
        have h4 : -(m - (N + 1 : ℤ)) - 1 = g r + r := hr
        rw [gap] at h3
        omega
    · have h2 : m < 0 := hx
      exact ⟨by change m - (g q : ℤ) < 0; omega, trivial⟩
  · have h1 : letterSpan (commOPE K (linePar n p)) {x | x.2 < 0} = ⊤ := Voa.span_word _
    rw [h1]
    exact Submodule.mem_top

omit hN in
/-- **There are equivariant maps that are not zero.** Let `g` be a flow, and let `ρ` and `σ` be representations of
`𝔤𝔩(M+n|L)` and of `𝔤𝔩(M|L)` of contravariant types. Then for some weight `w` there is an equivariant map from
`σ ⊗ (-g_q · str)` to `ρ ⊗ F` that is not zero, where `F` consists of the polynomials in the letters for the line spaces
with the flow. -/
theorem exists_flowMaps_ne_bot {ρ : GlRep K (rowParity (n := n) p) J} {l m : YoungDiagram} (hρ : ρ.IsContravariant l)
    {σ : GlRep K p J'} (hσ : σ.IsContravariant m) : ∃ w, flowMaps q g ρ (σ.addStr (-(g q : ℤ))) w ≠ ⊥ := by
  have : CharZero K := algebraRat.charZero K
  have := hσ.finite
  -- an equivariant map for the letters without a flow
  obtain ⟨Φ, hΦ, ⟨j, hj⟩, h⟩ := exists_hook_family (e := id) (f := id) Function.injective_id Function.injective_id
    (fun _ => rfl) (fun j => ⟨fun _ a ha => absurd ⟨a, rfl⟩ ha, fun _ => ⟨j, rfl⟩⟩) hρ hσ hρ.inHook hσ.inHook
  have h0 : Φ j ≠ 0 := fun h' => h j hj (by rw [h', map_zero])
  let N := ∑ s, gap g s
  have hN : ∀ s, gap g s ≤ N := fun s => Finset.single_le_sum (fun r _ => Nat.zero_le (gap g r)) (Finset.mem_univ s)
  let Ξ : Module.End K ((J →₀ K) ⊗[K] LineFree K n p) := TensorProduct.map LinearMap.id (fillMap K p g N (g q))
  -- the map of the letters commutes with the matrix units up to a multiple of the supertrace
  have h1 : ∀ x z, lineOp n (innerRep ρ) x (Ξ z) =
      Ξ (lineOp n (innerRep ρ) x z) + (if x.1 = x.2 then (g q : K) else 0) • Ξ z := fun x z => by
    induction z using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz, smul_add]; abel
    | tmul u f =>
      rw [lineOp_tmul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, lineOp_tmul,
        lineDer_fillMap hg, TensorProduct.tmul_add, TensorProduct.tmul_smul, add_assoc]
      refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl ?_)
      split_ifs with h2
      · rw [h2, Parity.add_self, signOp_even]
      · rw [zero_smul, zero_smul]
  have h2 := modeEnergy_letterSpan (K := K) (p := p) (δ := flowFreeDeg I g q) (flowBlockWeight g ρ) (flowModes I g q)
  refine exists_weightMaps_ne_bot (T := (J →₀ K) ⊗[K] LineFree K n p) (Φ := fun j => Ξ (Φ j))
    (modeEnergy_lineOp (fun _ _ => rfl) (fun _ _ => rfl) (wtOp_flowBlockWeight_op ρ)) h2.1 h2.2 (fun x j => ?_)
      (fun j => ?_) fun h' => h0 ?_
  · -- the family is equivariant
    have h3 : (σ.addStr (-(g q : ℤ))).act x j =
        σ.act x j + Finsupp.single j (if x.1 = x.2 then (g q : K) else 0) := by
      change σ.act x j + (if x.1 = x.2 then _ else 0) = _
      split_ifs with h4
      · congr 2
        obtain h5 | h5 := Nat.eq_zero_or_pos (g q)
        · rw [h5]; simp
        · rw [hg.odd h5, sgn_odd]
          simp
      · rw [Finsupp.single_zero]
    dsimp only
    rw [h1, hΦ x j, h3, map_add, Finsupp.linearCombination_single, Finsupp.apply_linearCombination]
    rfl
  · exact map_mem_tensorIn _ (Q := ⊤) (fun f _ => fillMap_mem hN f)
      (mem_tensorIn_iff.mpr fun _ => Submodule.mem_top)
  · -- the map of the letters is injective
    refine eq_zero_of_tensorCoord fun i => fillMap_injective hN (g q) ?_
    have h3 : ∀ z, tensorCoord i (Ξ z) = fillMap K p g N (g q) (tensorCoord i z) := fun z => by
      induction z using TensorProduct.inductionOn with
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul u f => rw [TensorProduct.map_tmul, tensorCoord_tmul, tensorCoord_tmul, map_smul]; rfl
    rw [← h3, show Ξ (Φ j) = 0 from congrFun h' j, map_zero, map_zero]

end Hook

end W1Infinity.BRST
