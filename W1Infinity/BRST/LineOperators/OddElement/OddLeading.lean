module

public import W1Infinity.BRST.LineOperators.LeadingTerms.HookLeading
public import W1Infinity.BRST.LineOperators.LeadingTerms.LetterOperators
public import W1Infinity.BRST.LineOperators.OddElement.OddReduction

/-!
# The leading terms of the reduction by an odd nilpotent element

Let `WithPairs I T` be the index set `I` with additional pairs `(i_t, o_t)` of an even and an odd index, and let `ρ` and
`σ` be representations of `𝔤𝔩(M+k+n|L+k)` and `𝔤𝔩(M+k|L+k)` for which all weights are at most zero. The leading map `θ`
(`hookLeading`) maps the vectors of the affine algebra of `𝔭` with the letters of `ρ` to `ρ ⊗ A`, where `A` is the free
supercommutative algebra of the letters `t_j₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎`. Let `ρ₋` and `σ₋` be the zero parts of `ρ` and
`σ`, and let `A₋` be the algebra of the letters for the index set `I`. This file compares the leading map for `ρ` with
the leading map for `ρ₋`, which is also denoted by `θ`.

* `oddRestr ρ`: the projection `κ` from `ρ ⊗ A` to `ρ₋ ⊗ A₋` that sets the letters `x_a`, `y_a` for the additional
  indices `a` and the basis vectors outside of `ρ₋` equal to zero (a case of `lineRestr`).
* `hookPoly_negExtIncl`: the leading part of the image of a vector `u` of the algebra for the index set `I` consists of
  the same words as the leading part of `u`.
* `oddRestr_zeroMode`: `κ` annihilates `θ(Dy)` for every linear map `θ` that commutes with the action of `𝔤𝔩(M+k|L+k)`.
* `hookLeading_of_reduces`: **if the vector `x` reduces to `u`, then `κ(θ(x)) = θ(u)`.**
* `hookLeading_oddReduction`: **the leading terms of the image** `F(Φ)` of a homomorphism `Φ` under the reduction of the
  line spaces (`oddReduction`) are the images of the leading terms of `Φ` under `κ`.
* `oddReduction_ne_zero`: **if `κ(θ(Φ_s)) ≠ 0` for a basis vector `s` of `σ₋`, then `F(Φ) ≠ 0`.**

All statements hold for every number `Ψ`. In the last two statements the basis of `ρ` is finite.

*Proof.* Let `x = f(u) + Dy`, where `f` is the inclusion of the algebra for the index set `I`. It maps the words in the
hatted currents and the letters to the words with the same letters, and it preserves the blocks of the letters. So the
leading part of `f(u)` consists of the same words as the leading part of `u`, and `κ(θ(f(u))) = θ(u)`. The derivation
`D` is the zero mode of a current of the larger algebra `𝔤𝔩(M+k|L+k)`, so `θ(Dy) = ∑_t E_{i_t o_t} θ(y)`
(`hookLeading_zeroMode`). The matrix unit `E_{i_t o_t}` replaces a letter by a letter with an additional index, or it
raises the weight of a basis vector of `ρ` at the index `i_t` and lowers the weight at the index `o_t`. As all weights
are at most zero, the result has a negative weight at the index `o_t`. So `κ(E_{i_t o_t} z) = 0` for all `z`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open scoped TensorProduct

/-! ### Matrix units with two indices outside of the smaller index set -/

section Restriction

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₀ : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity}
  {p₀ : I₀ → Parity} {J J₀ : Type*} {e : I₀ → I} {f : J₀ → J} (he : Function.Injective e) (hf : Function.Injective f)
  (hp : ∀ a, p (e a) = p₀ a)

/-- Let `a` and `b` be indices outside of `e(I₀)`. Then the restriction of the letters to the index set `I₀` annihilates
the image of the derivation `E_ab`. -/
private theorem freeRestr_lineDer_eq_zero {x : I × I} (h1 : x.1 ∉ Set.range e) (h2 : x.2 ∉ Set.range e)
    (v : LineFree K n p) : freeRestr he hp (lineDer K n p x v) = 0 := by
  -- the letters with an index outside of `e(I₀)`
  have hl : ∀ {a : I}, a ∉ Set.range e → (.inr (.inl a) : Fin n ⊕ (I ⊕ I)) ∉ Set.range (letterIncl n e) ∧
      (.inr (.inr a) : Fin n ⊕ (I ⊕ I)) ∉ Set.range (letterIncl n e) := fun {a} ha => by
    constructor
    · rintro ⟨k | b | b, hb⟩
      · exact Sum.inl_ne_inr hb
      · exact ha ⟨b, Sum.inl_injective (Sum.inr_injective hb)⟩
      · exact Sum.inr_ne_inl (Sum.inr_injective hb)
    · rintro ⟨k | b | b, hb⟩
      · exact Sum.inl_ne_inr hb
      · exact Sum.inl_ne_inr (Sum.inr_injective hb)
      · exact ha ⟨b, Sum.inr_injective (Sum.inr_injective hb)⟩
  refine Voa.linearMap_ext (f := freeRestr he hp ∘ₗ lineDer K n p x) (g := 0) ?_ (fun g m v _ hv => ?_) v
  · rw [LinearMap.comp_apply, lineDer_vac, map_zero, LinearMap.zero_apply]
  · have hv' : freeRestr he hp (lineDer K n p x v) = 0 := hv
    rw [LinearMap.comp_apply, LinearMap.zero_apply, lineDer_op, map_add, map_smul]
    have h3 : freeRestr he hp (Voa.op _ g m (lineDer K n p x v)) = 0 := by
      by_cases hg : g ∈ Set.range (letterIncl n e)
      · obtain ⟨c, rfl⟩ := hg
        rw [freeRestr_op, hv', map_zero]
      · exact freeRestr_op_eq_zero he hp hg m _
    have h4 : freeRestr he hp (Finsupp.linearCombination K (fun c => Voa.op _ c m v) (lineAct K n p x g)) = 0 := by
      rcases g with k | c | c
      · exact (congrArg _ (map_zero _)).trans (map_zero _)
      · change freeRestr he hp (Finsupp.linearCombination K _ (if x.1 = c then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K))) = 0
        split_ifs
        · rw [map_smul, map_smul, Finsupp.linearCombination_single, one_smul, freeRestr_op_eq_zero he hp (hl h2).1,
            smul_zero]
        · rw [map_zero, map_zero]
      · change freeRestr he hp (Finsupp.linearCombination K _ (if x.2 = c then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K))) = 0
        split_ifs
        · rw [Finsupp.linearCombination_single, one_smul, freeRestr_op_eq_zero he hp (hl h1).2]
        · rw [map_zero, map_zero]
    rw [h3, h4, smul_zero, add_zero]

/-- Let all weights of `τ` be at most zero, let the weights of the basis vectors in `f(J₀)` be zero for the index `b`,
and let `a ≠ b`. Then the vectors `E_ab u` have no components in `f(J₀)`. -/
private theorem basisRestr_op_eq_zero {τ : GlRep K p J} (hw : ∀ j a, τ.wt j a ≤ 0) {x : I × I} (h : x.1 ≠ x.2)
    (h0 : ∀ i, τ.wt (f i) x.2 = 0) (u : J →₀ K) : basisRestr hf (τ.op x u) = 0 := by
  have : CharZero K := algebraRat.charZero K
  induction u using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
  | single j c =>
    ext i
    rw [basisRestr_apply, GlRep.op_single, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply]
    by_contra h1
    have h2 := τ.wt_eq (right_ne_zero_of_mul h1) x.2
    have h3 := hw j x.2
    rw [h0, ite_eq_right (Ne.symm h), ite_eq_left rfl] at h2
    omega

/-- **The restriction to the smaller index sets annihilates the images of the matrix units `E_ab`** for two different
indices `a`, `b` outside of `e(I₀)`, if all weights of `τ` are at most zero, and if the weights of the basis vectors in
`f(J₀)` are zero for all indices outside of `e(I₀)`. -/
theorem lineRestr_lineOp_eq_zero {τ : GlRep K p J} (hw : ∀ j a, τ.wt j a ≤ 0)
    (h0 : ∀ i a, a ∉ Set.range e → τ.wt (f i) a = 0) {x : I × I} (h : x.1 ≠ x.2) (h1 : x.1 ∉ Set.range e)
    (h2 : x.2 ∉ Set.range e) (z : (J →₀ K) ⊗[K] LineFree K n p) : lineRestr he hf hp (lineOp n τ x z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | add z z' h h' => rw [map_add, map_add, h, h', add_zero]
  | tmul u v =>
    rw [lineOp_tmul, map_add, lineRestr_tmul, lineRestr_tmul, basisRestr_op_eq_zero hf hw h fun i => h0 i _ h2,
      freeRestr_lineDer_eq_zero he hp h1 h2, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

end Restriction

namespace Hook

open CosetBound

variable {K : Type*} [Field K] [Algebra ℚ K] {I T : Type*} [DecidableEq I] [DecidableEq T] {n : ℕ} {p : I → Parity}
  {J : Type*}

/-! ### The projection to the smaller index set -/

/-- **The projection `κ` to the smaller index set** `I`, from `ρ ⊗ A` to `ρ₋ ⊗ A₋`, where `A` and `A₋` are the free
supercommutative algebras of the letters `t_j`, `x_a`, `y_a` for the two index sets, and `ρ₋` is the zero part of `ρ`.
It sets the letters `x_a`, `y_a` for the additional indices `a` equal to zero, and also the basis vectors of `ρ` with a
weight that is not zero for an additional index. -/
abbrev oddRestr (ρ : GlRep K (rowParity (n := n) (pairsParity (T := T) p)) J) :
    (J →₀ K) ⊗[K] LineFree K n (pairsParity (T := T) p) →ₗ[K]
      ({j // ρ.IsZeroAt (rowEquiv I T n) j} →₀ K) ⊗[K] LineFree K n p :=
  lineRestr (e := (Sum.inl : I → WithPairs I T)) Sum.inl_injective Subtype.val_injective (pairsParity_inl p)

omit [DecidableEq I] [DecidableEq T] in
/-- The restriction of the letters commutes with the substitution of the hatted currents. -/
private theorem freeRestr_lineSubst (r s : Row n I) (m : ℤ) (v : LineFree K n (pairsParity (T := T) p)) :
    freeRestr Sum.inl_injective (pairsParity_inl p) (lineSubst K (pairsParity p) (oldRow r, oldRow s) m v) =
      lineSubst K p (r, s) m (freeRestr Sum.inl_injective (pairsParity_inl p) v) := by
  rcases r with i | a <;> rcases s with j | b
  · change freeRestr _ _ (lineSubst K (pairsParity p) (.inl i, .inl j) m v) = _
    rw [lineSubst_inl_inl, lineSubst_inl_inl]
    split_ifs
    · exact freeRestr_op _ _ (.inl i) m v
    · exact map_zero _
  · change freeRestr _ _ (lineSubst K (pairsParity p) (.inl i, .inr (.inl b)) m v) = _
    rw [lineSubst_inl_inr, lineSubst_inl_inr]
    split_ifs
    · exact freeRestr_op _ _ (.inr (.inl b)) m v
    · exact map_zero _
  · change freeRestr _ _ (lineSubst K (pairsParity p) (.inr (.inl a), .inl j) m v) = _
    rw [lineSubst_inr_inl, lineSubst_inr_inl]
    split_ifs
    · exact freeRestr_op _ _ (.inr (.inr a)) m v
    · exact map_zero _
  · exact map_zero _

variable (ρ : GlRep K (rowParity (n := n) (pairsParity (T := T) p)) J)

/-- The projection commutes with the operators that belong to the hatted currents. -/
private theorem oddRestr_tensorSubst (r s : Row n I) (m : ℤ) (z : (J →₀ K) ⊗[K] LineFree K n (pairsParity (T := T) p)) :
    oddRestr ρ (tensorSubst ρ (oldRow r, oldRow s) m z) = tensorSubst (hookZeroPart ρ) (r, s) m (oddRestr ρ z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' h h' => simp only [map_add, h, h']
  | tmul u v =>
    have h : ∀ c, basisRestr (Subtype.val_injective (p := fun j => ρ.IsZeroAt (rowEquiv I T n) j)) (ρ.signOp c u) =
        (hookZeroPart ρ).signOp c (basisRestr Subtype.val_injective u) := fun c => by
      ext j
      rw [GlRep.signOp_apply, basisRestr_apply, basisRestr_apply, GlRep.signOp_apply]
      rfl
    rw [tensorSubst_tmul]
    refine (congrArg₂ (· ⊗ₜ[K] ·) (h _) (freeRestr_lineSubst r s m v)).trans ?_
    rw [rowParity_oldRow, rowParity_oldRow]
    rfl

variable (q : Fin n)

/-- The projection commutes with the substitution of the letters. -/
theorem oddRestr_letterSubst (a : Neg I q ⊕ {j // ρ.IsZeroAt (rowEquiv I T n) j}) (m : ℤ)
    (z : LineFree K n (pairsParity (T := T) p) × (J →₀ K) ⊗[K] LineFree K n (pairsParity (T := T) p)) :
    (freeRestr Sum.inl_injective (pairsParity_inl p)).prodMap (oddRestr ρ)
        (letterSubst q ρ (Sum.map (negMap q) Subtype.val a) m z) =
      letterSubst q (hookZeroPart ρ) a m
        ((freeRestr Sum.inl_injective (pairsParity_inl p)).prodMap (oddRestr ρ) z) := by
  rcases a with x | j
  · exact Prod.ext (freeRestr_lineSubst x.1.1 x.1.2 m z.1) (oddRestr_tensorSubst ρ x.1.1 x.1.2 m z.2)
  · change (freeRestr Sum.inl_injective (pairsParity_inl p)).prodMap (oddRestr ρ) (letterSubst q ρ (.inr j.1) m z) = _
    rw [letterSubst_inr, letterSubst_inr]
    split_ifs
    · refine Prod.ext (map_zero (freeRestr Sum.inl_injective (pairsParity_inl p))) ?_
      change basisRestr Subtype.val_injective (Finsupp.single j.1 1) ⊗ₜ[K] freeRestr _ _ z.1 = _
      congr 1
      classical
      ext i
      rw [basisRestr_apply, Finsupp.single_apply, Finsupp.single_apply]
      exact ite_congr (propext Subtype.val_injective.eq_iff) (fun _ => rfl) fun _ => rfl
    · exact map_zero _

/-! ### The leading terms -/

variable [Fintype I] [Fintype T] (Ψ : K)

/-- The inclusion of the smaller algebra maps words to words. -/
private theorem negExtIncl_word (l : List ((Neg I q ⊕ {j // ρ.IsZeroAt (rowEquiv I T n) j}) × ℤ)) :
    negExtIncl q Ψ ρ (Voa.word _ l) = Voa.word _ (l.map fun x => (Sum.map (negMap q) Subtype.val x.1, x.2)) := by
  induction l with
  | nil => exact VertexAlgHom.map_vac _
  | cons x l ih => rw [List.map_cons, Voa.word_cons, Voa.word_cons, IsSublist.hom_op, ih]

omit [Algebra ℚ K] [Fintype I] [Fintype T] in
/-- The inclusion preserves the numbers of the blocks. -/
private theorem lettersKind_map (a : Neg I q ⊕ {j // ρ.IsZeroAt (rowEquiv I T n) j}) :
    lettersKind q (Sum.map (negMap (T := T) q) Subtype.val a) = lettersKind q a := by
  rcases a with ⟨⟨i | a, j | b⟩, hx⟩ | j <;> rfl

/-- The supercommuting letters for the index set `I` and the zero part of `ρ` are a part of the letters for the larger
index set and `ρ`. -/
theorem poly_isSublist : IsSublist (commOPE K ((negOPE p q Ψ).extend (negRep q Ψ (hookZeroPart ρ))).par)
    (commOPE K ((negOPE (pairsParity p) q Ψ).extend (negRep q Ψ ρ)).par) (Sum.map (negMap q) Subtype.val) where
  par := (negExt_isSublist p q Ψ ρ).par
  lin _ _ := Finsupp.mapDomain_zero.symm
  simple _ _ := rfl
  double _ _ := rfl

/-- **The leading part of the image of a vector of the smaller algebra** under the inclusion `f` is the image of the
leading part: it consists of the same words. -/
theorem hookPoly_negExtIncl (u : NegExt q Ψ (hookZeroPart ρ)) : hookPoly q Ψ ρ (negExtIncl q Ψ ρ u) =
    (poly_isSublist ρ q Ψ).hom (hookPoly q Ψ (hookZeroPart ρ) u) := by
  have hΛ := isLeading_hookPoly q Ψ ρ
  have hΛ₀ := isLeading_hookPoly q Ψ (hookZeroPart ρ)
  have h1 : LinearMap.eqLocus (hookPoly q Ψ ρ ∘ₗ (negExtIncl q Ψ ρ).toLinearMap)
      ((poly_isSublist ρ q Ψ).hom.toLinearMap ∘ₗ hookPoly q Ψ (hookZeroPart ρ)) = ⊤ := by
    rw [eq_top_iff, ← hΛ₀.span]
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · -- the images of the creation modes of the currents of `𝔤𝔩(M|L)`
      rintro _ ⟨a, m, v, ha, hm, rfl⟩
      change hookPoly q Ψ ρ (negExtIncl q Ψ ρ (Voa.op _ a m v)) = (poly_isSublist ρ q Ψ).hom (hookPoly q Ψ _ _)
      have h2 : hookPoly q Ψ ρ (negExtIncl q Ψ ρ (Voa.op _ a m v)) = 0 := by
        rw [IsSublist.hom_op, ← LinearMap.mem_ker, hΛ.ker]
        exact Submodule.subset_span ⟨_, m, _, (lettersKind_map ρ q a).trans ha, hm, rfl⟩
      have h3 : hookPoly q Ψ (hookZeroPart ρ) (Voa.op _ a m v) = 0 := by
        rw [← LinearMap.mem_ker, hΛ₀.ker]
        exact Submodule.subset_span ⟨a, m, v, ha, hm, rfl⟩
      rw [h2, h3, map_zero]
    · -- the block words
      rintro _ ⟨l, hl, rfl⟩
      change hookPoly q Ψ ρ (negExtIncl q Ψ ρ (Voa.word _ l)) = (poly_isSublist ρ q Ψ).hom (hookPoly q Ψ _ _)
      have h2 : IsBlockWord (lettersKind q) (l.map fun x =>
          (Sum.map (negMap (T := T) q) (Subtype.val : {j // ρ.IsZeroAt (rowEquiv I T n) j} → J) x.1, x.2)) := by
        refine ⟨fun y hy => ?_, ?_⟩
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact ⟨(hl.1 x hx).1, fun h => (hl.1 x hx).2 ((lettersKind_map ρ q x.1).symm.trans h)⟩
        · rw [List.map_map, List.map_congr_left (g := fun x => lettersKind q x.1) fun x _ => lettersKind_map ρ q x.1]
          exact hl.2
      rw [negExtIncl_word, hΛ.word _ h2, hΛ₀.word l hl, List.map_id, List.map_id,
        Voa.hom_word (poly_isSublist ρ q Ψ).hom_gen]
  exact LinearMap.mem_eqLocus.mp (h1 ▸ Submodule.mem_top : u ∈ _)

/-- The projection commutes with the substitution of the letters, on the polynomials in the letters for the smaller
index set. -/
private theorem oddRestr_polySubst (s : LettersPoly q Ψ (hookZeroPart ρ)) :
    (freeRestr Sum.inl_injective (pairsParity_inl p)).prodMap (oddRestr ρ)
        (polySubst q Ψ ρ ((poly_isSublist ρ q Ψ).hom s)) = polySubst q Ψ (hookZeroPart ρ) s := by
  refine Voa.linearMap_ext (M := LineFree K n p × ({j // ρ.IsZeroAt (rowEquiv I T n) j} →₀ K) ⊗[K] LineFree K n p)
    (f := (freeRestr Sum.inl_injective (pairsParity_inl p)).prodMap (oddRestr ρ) ∘ₗ polySubst q Ψ ρ ∘ₗ
      (poly_isSublist ρ q Ψ).hom.toLinearMap) (g := polySubst q Ψ (hookZeroPart ρ)) ?_ (fun a m v hm hv => ?_) s
  · change (freeRestr _ _).prodMap (oddRestr ρ) (polySubst q Ψ ρ ((poly_isSublist ρ q Ψ).hom (vac (𝕜 := K)))) = _
    rw [VertexAlgHom.map_vac]
    refine (congrArg _ (polySubst_vac q Ψ ρ)).trans (Eq.trans ?_ (polySubst_vac q Ψ _).symm)
    exact Prod.ext (freeRestr_vac Sum.inl_injective (pairsParity_inl p)) (map_zero (oddRestr ρ))
  · change (freeRestr _ _).prodMap (oddRestr ρ) (polySubst q Ψ ρ ((poly_isSublist ρ q Ψ).hom v)) = _ at hv
    change (freeRestr _ _).prodMap (oddRestr ρ) (polySubst q Ψ ρ ((poly_isSublist ρ q Ψ).hom (Voa.op _ a m v))) = _
    rw [IsSublist.hom_op, polySubst_op _ _ _ _ hm, polySubst_op _ _ _ _ hm, ← hv]
    exact oddRestr_letterSubst ρ q a m _

/-- **The leading terms of the image of a vector of the smaller algebra** under the inclusion `f`: `κ(θ(f(u))) = θ(u)`.
-/
private theorem oddRestr_hookLeading_negExtIncl (u : NegExt q Ψ (hookZeroPart ρ)) :
    oddRestr ρ (hookLeading q Ψ ρ (negExtIncl q Ψ ρ u)) = hookLeading q Ψ (hookZeroPart ρ) u := by
  rw [hookLeading_apply, hookLeading_apply, hookPoly_negExtIncl, ← oddRestr_polySubst]
  rfl

variable {ρ q Ψ} (hρ : ∀ j r, ρ.wt j r ≤ 0)
include hρ

/-- **The projection annihilates the leading terms of the images of the odd derivation.** Let all weights of `ρ` be at
most zero, and let `θ` be a linear map to `ρ ⊗ A` that commutes with the zero modes of the currents of `𝔤𝔩(M+k|L+k)`.
Then `κ(θ(Dy)) = 0` for all `y`. -/
theorem oddRestr_zeroMode {θ : NegExt q Ψ ρ →ₗ[K] (J →₀ K) ⊗[K] LineFree K n (pairsParity (T := T) p)}
    (hθ : ∀ x v, θ (prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X x) v) = lineOp n (innerRep ρ) x (θ v))
    (y : NegExt q Ψ ρ) : oddRestr ρ (θ (prod (𝕜 := K) 0 (negIncl q Ψ ρ (oddCurr T p q Ψ)) y)) = 0 := by
  -- the additional indices do not belong to `I`
  have h1 : ∀ t : T ⊕ T, (.inr t : WithPairs I T) ∉ Set.range (Sum.inl : I → WithPairs I T) := by
    rintro t ⟨a, ha⟩
    exact Sum.inl_ne_inr ha
  rw [oddCurr, map_sum, VertexAlgebraTools.prod_sum_left, map_sum, map_sum]
  refine Finset.sum_eq_zero fun t _ => (congrArg (oddRestr ρ) (hθ _ y)).trans ?_
  refine lineRestr_lineOp_eq_zero _ _ _ (fun j a => hρ j (.inr a)) (fun i a ha => ?_)
    (fun h => Sum.inl_ne_inr (Sum.inr_injective h)) (h1 _) (h1 _) _
  rcases a with a | t
  · exact absurd ⟨a, rfl⟩ ha
  · exact i.2 t

/-- **The leading terms and the reduction.** Let all weights of `ρ` be at most zero. If the vector `x` reduces to `u`,
then the leading terms of `u` are the images of the leading terms of `x` under the projection `κ`. -/
theorem hookLeading_of_reduces {x : NegExt q Ψ ρ} {u : NegExt q Ψ (hookZeroPart ρ)}
    (h : ReducesModExact (negExtIncl q Ψ ρ) (negIncl q Ψ ρ (oddCurr T p q Ψ)) x u) :
    oddRestr ρ (hookLeading q Ψ ρ x) = hookLeading q Ψ (hookZeroPart ρ) u := by
  obtain ⟨y, rfl⟩ := h
  rw [map_add, map_add, oddRestr_zeroMode hρ (hookLeading_zeroMode q Ψ ρ), add_zero, oddRestr_hookLeading_negExtIncl]

variable {J' : Type*} {σ : GlRep K (pairsParity (T := T) p) J'} [Finite J] (hσ : ∀ j a, σ.wt j a ≤ 0)

/-- **The leading terms of the image of a homomorphism** under the reduction by the odd nilpotent element are the images
of the leading terms of the homomorphism under the projection `κ`. -/
theorem hookLeading_oddReduction (Φ : hookLine q Ψ ρ σ) (j : {j // σ.IsZeroAt (Equiv.refl (WithPairs I T)) j}) :
    hookLeading q Ψ (hookZeroPart ρ) ((oddReduction hρ hσ Φ).1 j) = oddRestr ρ (hookLeading q Ψ ρ (Φ.1 j)) :=
  (hookLeading_of_reduces hρ (reduces_oddReduction hρ hσ Φ j)).symm

/-- **A criterion for a nonzero image under the reduction.** Suppose that for a basis vector `s` of `σ` whose weights
are zero for all additional indices the projection `κ` does not annihilate the leading terms of `Φ_s`. Then the image of
`Φ` under the reduction by the odd nilpotent element is not zero. -/
theorem oddReduction_ne_zero {Φ : hookLine q Ψ ρ σ} (j : {j // σ.IsZeroAt (Equiv.refl (WithPairs I T)) j})
    (h : oddRestr ρ (hookLeading q Ψ ρ (Φ.1 j)) ≠ 0) : oddReduction hρ hσ Φ ≠ 0 := fun h0 => h <| by
  rw [← hookLeading_oddReduction hρ hσ, h0]
  exact map_zero _

end Hook

end W1Infinity.BRST
