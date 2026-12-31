module

public import W1Infinity.BRST.SpectralFlow.Count.RowSteps
public import W1Infinity.BRST.SpectralFlow.Count.SourceMaps

import VertexAlgebraTools.Representations.SymmetricPowerType
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Steps on the side of the source: the letters `y_a`, `t̄_r` and the rows of the right block

Let `I` be the index set of `𝔤𝔩(M - k|L)`. The rows of the second factor `𝔤𝔩(M|L)` are the rows `Row k I = Fin k ⊕ I`:
the `k` rows of the right block and the rows of `I`. The source of the equivariant maps is
a representation `Y` of `𝔤𝔩(S')` for a set `S'` of rows that contains `I`, restricted to `𝔤𝔩(I)` (`setInner`), with the
weights `∑_{r ∈ S'} Γ'(r) wt_j(r)` on its basis vectors (`gapWeight`). The letters are those of the algebra
`LineFree K (n + k) p`: the letters `t_s` with `s < n` belong to the rows of the left block, the letters `t_{n+r}`, also
written `t̄_r`, to the rows `r < k` of the right block, and `x_a`, `y_a` to the indices `a ∈ I`. The letter of a
row of `S'` is `colLetter n`: `t̄_r` for the row `r < k`, and `y_a` for `a ∈ I`. The field has characteristic zero.

* `colLetter n`: the letters of the rows on the side of the source.
* `exists_isSeparation_cols`: **the block of the letters `y_a`, `a ∈ I`, and `t̄_r`, `r ∈ S'`, with one mode `m₀`.** The
  polynomials of degree `b` in these letters are the restriction to `𝔤𝔩(I)` of the symmetric power `Sym^b(V_{S'})` of
  the defining representation of `𝔤𝔩(S')`.
* `DimLE.of_srcIsSeparation`, `DimLE.of_srcTranspose`, `DimLE.of_srcSum`: the separation of a block of letters, the
  transposition of a factor `S` of the target into the factor `S^*` of the source, and the decomposition of the source
  into a direct sum, for maps with weights on the source.
* `dimLE_colStep`: **the step for such a block.** If the letter of the row `i ∈ S'` has the weight `D + Γ'(i)`, then the
  equivariant maps from `Y` are bounded by those from representations `Y_ν` of `𝔤𝔩(S')` of the contravariant types `ν`
  without the letters of the block, where `ν/m` is a horizontal strip. The weight of this step is `D (|ν| - |m|)`.
* `dimLE_srcBranchStep`: **the step for a row `r < k` of the source**, which is removed from `S'`. The equivariant
  maps from `Y` of the type `m` are bounded by those from representations of `𝔤𝔩(S' ∖ r)` of the types `ν`, where `m/ν`
  is a horizontal strip. The weight of this step is `Γ'(r) (|m| - |ν|)`.

*Proof of `dimLE_colStep`.* Separate the block (`exists_isSeparation_cols`, `DimLE.of_srcIsSeparation`): a map from `Y`
to `τ ⊗ F` is given by its components to `(τ ⊗ Sym^b(V_{S'})) ⊗ F'`, where `F'` contains only the other letters. The
transposition of the factor `Sym^b(V_{S'})` gives maps from `Sym^b(V_{S'})^* ⊗ Y` to `τ ⊗ F'` (`DimLE.of_srcTranspose`):
the vector `s^* ⊗ u` is mapped to the component `s` of `f(u)`. The monomial `s` with the exponents `s_i` has the weight
`∑_i s_i (D + Γ'(i)) = D b + ∑_i Γ'(i) s_i`, and `s^*` has the weights `-s_i`. So the weight of `s^* ⊗ u_j` as a vector
of the source is `gapWeight Γ' (s^* ⊗ u_j) - D b`. By the Pieri rule for `𝔤𝔩(S')` the representation
`Sym^b(V_{S'})^* ⊗ Y` is a direct sum of representations `Y_ν` of different contravariant types `ν`, where `ν/m` is a
horizontal strip with `b` cells (`IsContravariant.tensor_row` with `IsCovariant.dual` of `isCovariant_sym`). The
isomorphism commutes with the diagonal matrix units of `𝔤𝔩(S')`, so it preserves `gapWeight Γ'`, and `DimLE.of_srcSum`
gives the claim.

*Proof of `dimLE_srcBranchStep`.* By the branching rule (`IsContravariant.restrict`) the restriction of `Y` to
`𝔤𝔩(S' ∖ r)` is a direct sum of representations of different contravariant types `ν`, where `m/ν` is a horizontal strip,
and the diagonal matrix unit of the row `r` acts on the summand of the type `ν` as the number `-(|m| - |ν|)`. So the
weight `gapWeight Γ'` of the source is `gapWeight Γ'` of the summand minus `Γ'(r)(|m| - |ν|)` (`DimLE.of_srcSum`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

namespace Hook

/-! ### The letters of the rows on the side of the source -/

section Letters

variable {I : Type*} (n : ℕ) {k : ℕ}

/-- **The letter of a row of `𝔤𝔩(M|L)` on the side of the source**: `t̄_r = t_{n+r}` for a row `r < k`, and
`y_a` for the row `a` of `I`. -/
def colLetter : Row k I → Fin (n + k) ⊕ (I ⊕ I) := Sum.elim (fun r => .inl (Fin.natAdd n r)) fun a => .inr (.inr a)

/-- Different rows have different letters. -/
theorem colLetter_injective : Function.Injective (colLetter (I := I) n (k := k)) := by
  rintro (r | a) (r' | a') h
  · have h1 := congrArg Fin.val (Sum.inl_injective h)
    simp only [Fin.val_natAdd] at h1
    exact congrArg Sum.inl (Fin.ext (by omega))
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · exact congrArg Sum.inr (Sum.inr_injective (Sum.inr_injective h))

end Letters

section Block

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K] {I : Type*} [DecidableEq I] {n k : ℕ} {p : I → Parity}
  {S' : Finset (Row k I)} (hS : ∀ a, (.inr a : Row k I) ∈ S')

/-- **The block of the letters `y_a` and `t̄_r` of the rows in `S'`**, with the mode `m₀`. There are maps from the
algebra `F` of the letters to `Sym^b(V_{S'}) ⊗ F`, `b = 0, 1, 2, …`, that separate these letters from the others. Here
`V_{S'}` is the defining representation of `𝔤𝔩(S')`, restricted to `𝔤𝔩(I)`. The letters of `P` have negative modes, and
`Q` contains all letters of `P` that do not belong to the block. The weight of a monomial is the sum of the weights of
its letters. -/
theorem exists_isSeparation_cols (δ : Fin (n + k) ⊕ (I ⊕ I) → ℤ → ℤ) {P Q : Set ((Fin (n + k) ⊕ (I ⊕ I)) × ℤ)}
    (hP : ∀ x ∈ P, x.2 < 0) {m₀ : ℤ} (hPQ : ∀ x ∈ P, (∀ i ∈ S', x ≠ (colLetter n i, m₀)) → x ∈ Q) :
    ∃ C : ∀ b, LineFree K (n + k) p →ₗ[K] (SymIndex (setPar p S') b →₀ K) ⊗[K] LineFree K (n + k) p,
      IsSeparation δ P Q (fun b => setInner hS (sym K (setPar p S') b))
        (fun _ s => ∑ i, (s.1 i : ℤ) * δ (colLetter n i.1) m₀) C := by
  have hγ : Function.Injective fun i : S' => colLetter n i.1 := (colLetter_injective n).comp Subtype.val_injective
  let T : GlRep K p (Σ b, SymIndex (setPar p S') b) := setInner hS (symAll K (setPar p S'))
  -- the images of the letters `y_a` under the matrix units
  let A : I × I → S' → S' →₀ K := fun x i => if innerRow hS x.2 = i then Finsupp.single (innerRow hS x.1) 1 else 0
  refine exists_isSeparation (K := K) (p := p) (r := setPar p S') hγ (fun i => ?_) (T := T) rfl
    (S := fun b => setInner hS (sym K (setPar p S') b))
    (fun b => ⟨fun x => (isHom_sigmaProj (fun b => sym K (setPar p S') b) b).map_op
      (innerRow hS x.1, innerRow hS x.2), (isHom_sigmaProj (fun b => sym K (setPar p S') b) b).map_sign⟩)
    (fun x => symAll_op_one K (setPar p S') (innerRow hS x.1, innerRow hS x.2)) (A := A) (fun x i u => ?_)
    (fun x i => ?_) (fun x a ha b hb => ?_) δ hP fun x hx h => hPQ x hx fun i hi hxi => ?_
  · obtain ⟨r | a, hi⟩ := i <;> rfl
  · -- the matrix units act on the variables as on the letters `y_a`, and the letters `t̄_r` are invariant
    change (symAll K (setPar p S')).op (innerRow hS x.1, innerRow hS x.2) (mulAll K (setPar p S') i u) = _
    rw [symAll_op_mulAll]
    refine congrArg₂ (· + ·) rfl ?_
    change _ = Finsupp.linearCombination K _ (if innerRow hS x.2 = i then _ else 0)
    split_ifs
    · rw [Finsupp.linearCombination_single, one_smul]
    · rw [map_zero]
  · obtain ⟨r | a, hi⟩ := i
    · have h1 : innerRow hS x.2 ≠ ⟨.inl r, hi⟩ := fun h => Sum.inr_ne_inl (congrArg Subtype.val h)
      change (0 : (Fin (n + k) ⊕ (I ⊕ I)) →₀ K) = Finsupp.mapDomain _ (if innerRow hS x.2 = ⟨.inl r, hi⟩ then _ else 0)
      rw [ite_eq_right h1, Finsupp.mapDomain_zero]
    · change (if x.2 = a then Finsupp.single (Sum.inr (Sum.inr x.1)) 1 else (0 : (Fin (n + k) ⊕ (I ⊕ I)) →₀ K)) =
        Finsupp.mapDomain _ (if innerRow hS x.2 = ⟨.inr a, hi⟩ then Finsupp.single (innerRow hS x.1) 1 else 0)
      by_cases h1 : x.2 = a
      · subst h1
        rw [ite_eq_left rfl, ite_eq_left (show innerRow hS x.2 = ⟨.inr x.2, hi⟩ from rfl), Finsupp.mapDomain_single]
        rfl
      · have h2 : innerRow hS x.2 ≠ ⟨.inr a, hi⟩ := fun h => h1 (Sum.inr_injective (congrArg Subtype.val h))
        rw [ite_eq_right h1, ite_eq_right h2, Finsupp.mapDomain_zero]
  · -- the other letters are mapped to combinations of the other letters
    rintro ⟨⟨r, hr⟩, rfl⟩
    rcases a with s | a | a
    · exact absurd hb (Finset.notMem_empty _)
    · change _ ∈ (if x.1 = a then -Parity.koszulSign K (p x.1 + p x.2) (p a) • Finsupp.single (Sum.inr (Sum.inl x.2)) 1
        else (0 : (Fin (n + k) ⊕ (I ⊕ I)) →₀ K)).support at hb
      split_ifs at hb
      · have h1 := Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hb))
        rcases r with s | c
        · exact absurd h1 Sum.inl_ne_inr
        · exact absurd (Sum.inr_injective h1) Sum.inr_ne_inl
      · exact absurd hb (Finset.notMem_empty _)
    · exact ha ⟨innerRow hS a, rfl⟩
  · subst hxi
    rcases h with h | h
    · exact h rfl
    · exact h ⟨⟨i, hi⟩, rfl⟩

end Block

end Hook

/-! ### Separation, transposition and direct sums with weights on the source -/

/-- A multiple of an eigenvector: if `x + b y = c y + d y`, then `a x = (c - b)(a y) + d (a y)`. -/
private theorem smul_eq_of_add_eq {K T : Type*} [Field K] [AddCommGroup T] [Module K T] {x y : T} {b c d : K}
    (h : x + b • y = c • y + d • y) (a : K) : a • x = (c - b) • a • y + d • a • y := by
  rw [eq_sub_of_add_eq h]
  module

/-- The operator of the weights on a multiple of a basis vector. -/
private theorem wtOp_single {K L : Type*} [Field K] (κ' : L → ℤ) (x : L) (a : K) :
    wtOp K κ' (Finsupp.single x a) = (κ' x : K) • Finsupp.single x a := by
  classical
  ext y
  rw [wtOp_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases hxy : x = y
  · rw [hxy]
  · rw [Finsupp.single_eq_of_ne (Ne.symm hxy), mul_zero, mul_zero]

section General

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity} {J J' : Type*}
  {δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ} {P Q : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)} {τ : GlRep K p J} {k : J → ℤ}
  {σ : GlRep K p J'} {κ : J' → ℤ} {w : ℤ} {A : Type*}

/-- **The separation of a block of letters**, with weights on the source. Let the maps `C b : F → S b ⊗ F` separate a
block of letters from the others (`IsSeparation`). The equivariant maps of the weight `w` from `σ` to `τ ⊗ F` with
letters in `P` are bounded by those from `σ` to `(τ ⊗ S b) ⊗ F` with letters in `Q`, for all `b`. -/
theorem DimLE.of_srcIsSeparation {β : Type*} {B : β → Type*} {S : ∀ b, GlRep K p (B b)} {κS : ∀ b, B b → ℤ}
    {C : ∀ b, LineFree K n p →ₗ[K] (B b →₀ K) ⊗[K] LineFree K n p} (hC : IsSeparation δ P Q S κS C)
    {A' : β → Type*}
    (h : ∀ b, DimLE (srcWeightMaps (lineOp n (τ.tensor (S b))) (modeEnergy n p δ fun x : J × B b => k x.1 + κS b x.2)
      (tensorIn _ (letterSpan _ Q)) σ κ w) (A' b)) (he : ∃ e : (Σ b, A' b) → A, Function.Injective e) :
    DimLE (srcWeightMaps (lineOp n τ) (modeEnergy n p δ k) (tensorIn _ (letterSpan _ P)) σ κ w) A := by
  refine .of_family (fun b => LinearMap.compRight K (stepMap (C b))) (fun b f hf => ?_) (fun f _ hf => ?_) h he
  · have h1 := comp_mem_srcWeightMaps (g := stepMap (C b)) (c := 0) (O' := lineOp n (τ.tensor (S b)))
      (E' := modeEnergy n p δ fun x : J × B b => k x.1 + κS b x.2) (P' := tensorIn _ (letterSpan _ Q))
      (fun x t _ => stepMap_lineOp τ (hC.lineDer b x) t) (fun t _ => by
        rw [Int.cast_zero, zero_smul, add_zero]
        exact stepMap_modeEnergy (hC.degOp b) t) (fun t ht => stepMap_mem (hC.mem b) ht) hf
    rwa [sub_zero] at h1
  · exact LinearMap.ext fun u => (eq_zero_of_stepMap hC.eq_zero fun b => LinearMap.congr_fun (hf b) u : f u = 0)

/-- **The transposition of a factor of the target.** Let `S` be a representation with a finite basis whose vectors have
the weights `κS`. An equivariant map `f` from `σ` to `(τ ⊗ S) ⊗ F` defines the map from `S^* ⊗ σ` to `τ ⊗ F` that maps
`s^* ⊗ u` to the component `s` of `f(u)`, with a sign. This map is injective, and it maps the maps of the weight `w`
with the weights `κ` on the source to the maps of the weight `w` with the weights `κ j - κS s` on `s^* ⊗ u_j`. So the
first space is bounded by the second one. -/
theorem DimLE.of_srcTranspose {B : Type*} [Fintype B] {S : GlRep K p B} {κS : B → ℤ}
    (h : DimLE (srcWeightMaps (lineOp n τ) (modeEnergy n p δ k) (tensorIn _ (letterSpan _ Q)) (S.dual.tensor σ)
      (fun x => κ x.2 - κS x.1) w) A) :
    DimLE (srcWeightMaps (lineOp n (τ.tensor S)) (modeEnergy n p δ fun x : J × B => k x.1 + κS x.2)
      (tensorIn _ (letterSpan _ Q)) σ κ w) A := by
  refine .of_map (transposeMap τ S) (fun f hf => ?_) (fun f _ h0 => eq_zero_of_transposeMap h0) h
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨fun x => transposeMap_op (h1 x), fun v => ?_,
    transposeMap_mem fun s u => map_mem_tensorIn _ (fun f hf => hf) (h3 u)⟩
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero, smul_zero, add_zero]
  | add u v hu hv =>
    simp only [map_add, hu, hv, smul_add]
    abel
  | single sj a =>
    obtain ⟨s, j⟩ := sj
    -- the component `s` of `f(u_j)` has the weight `w + κ j - κS s`
    have h4 := signComponent_modeEnergy (τ := τ) (S := S) δ k κS s (f (Finsupp.single j 1))
    rw [h2, wtOp_single, map_smul, map_add, map_smul, map_smul] at h4
    have h5 : Finsupp.single (s, j) a = coordTensor (Finsupp.single s a) (Finsupp.single j 1) := by
      rw [coordTensor_single, mul_one]
    rw [wtOp_single, map_smul, h5, transposeMap_pair, map_smul]
    push_cast
    exact smul_eq_of_add_eq (T := (J →₀ K) ⊗[K] LineFree K n p) h4.symm a

omit [Algebra ℚ K] in
/-- **Decomposition of the source.** Let the representation `σ` be isomorphic to the direct sum of the representations
`Y ν`, and let the operator of the weights `κ` of the basis vectors of `σ` be the operator of the weights `κ' ν` plus
the number `c ν` on the summand `Y ν`. The equivariant maps of the weight `w` from `σ` are bounded by those of the
weights `w + c ν` from `Y ν`, for all `ν`. -/
theorem DimLE.of_srcSum {T : Type*} [AddCommGroup T] [Module K T] {O : I × I → Module.End K T}
    {E : Module.End K T} {S : Submodule K T} {N : Type*} {L : N → Type*} {Y : ∀ ν, GlRep K p (L ν)}
    (g : (J' →₀ K) ≃ₗ[K] ((Σ ν, L ν) →₀ K)) (hg : σ.IsHom (sigma Y) g) {κ' : ∀ ν, L ν → ℤ} {c : N → ℤ}
    (hκ : ∀ u s, g (wtOp K κ u) s = (κ' s.1 s.2 + c s.1 : ℤ) * g u s) {A' : N → Type*}
    (h : ∀ ν, DimLE (srcWeightMaps O E S (Y ν) (κ' ν) (w + c ν)) (A' ν))
    (he : ∃ e : (Σ ν, A' ν) → A, Function.Injective e) :
    DimLE (srcWeightMaps O E S σ κ w) A := by
  -- the restrictions of the maps to the summands
  let ι : ∀ ν, (L ν →₀ K) →ₗ[K] (J' →₀ K) := fun ν => g.symm.toLinearMap ∘ₗ sigmaIncl K L ν
  have hι : ∀ ν v, ι ν v = g.symm (sigmaIncl K L ν v) := fun _ _ => rfl
  have hιop : ∀ ν x v, ι ν ((Y ν).op x v) = σ.op x (ι ν v) := fun ν => (hg.symm.comp (isHom_sigmaIncl Y ν)).map_op
  have hκι : ∀ ν u, wtOp K κ (ι ν u) = ι ν (wtOp K (κ' ν) u) + (c ν : K) • ι ν u := fun ν u => by
    refine g.injective (Finsupp.ext fun s => ?_)
    rw [hκ, map_add, map_smul, hι, hι, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    obtain ⟨ν', j⟩ := s
    by_cases hν : ν = ν'
    · subst hν
      rw [sigmaIncl_apply, sigmaIncl_apply, wtOp_apply]
      push_cast
      ring
    · rw [sigmaIncl_apply_of_ne hν, sigmaIncl_apply_of_ne hν, mul_zero, mul_zero, add_zero]
  refine .of_family (fun ν => LinearMap.lcomp K T (ι ν)) (fun ν f hf => ?_) (fun f _ hf => ?_) h he
  · obtain ⟨h1, h2, h3⟩ := hf
    refine ⟨fun x u => ?_, fun u => ?_, fun u => h3 _⟩
    · change f (ι ν ((Y ν).op x u)) = O x (f (ι ν u))
      rw [hιop, h1]
    · change E (f (ι ν u)) = f (ι ν (wtOp K (κ' ν) u)) + ((w + c ν : ℤ) : K) • f (ι ν u)
      rw [h2, hκι, map_add, map_smul, Int.cast_add, add_smul]
      abel
  · -- a map is zero if its restrictions to all summands are zero
    have h1 : f ∘ₗ g.symm.toLinearMap = 0 := linearMap_ext_sigma fun ν u => LinearMap.congr_fun (hf ν) u
    refine LinearMap.ext fun u => ?_
    have h2 := LinearMap.congr_fun h1 (g u)
    rwa [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h2

end General

namespace Hook

/-! ### The steps -/

section Steps

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] [Fintype I] {n k : ℕ} {p : I → Parity}
  {S' : Finset (Row k I)} (hS : ∀ a, (.inr a : Row k I) ∈ S') {J J' : Type*} {Y : GlRep K (setPar p S') J'}
  {m : YoungDiagram} (hY : Y.IsContravariant m) (Γ' : Row k I → ℤ) {w : ℤ} {A : Type*} {A' : YoungDiagram → Type*}
include hY

omit [Fintype I] in
/-- **The step for the letters `y_a`, `t̄_r` of one mode on the side of the source.** Let `Y` be a representation of
`𝔤𝔩(S')` of contravariant type `m` with the weights `gapWeight Γ' Y` on its basis vectors, and let the letter of every
row `i ∈ S'` with the mode `m₀` have the weight `D + Γ'(i)`. The equivariant maps of the weight `w` from `Y` to
`τ ⊗ F` with letters in `P` are bounded by those of the weights `w - D (|ν| - |m|)` from `Y'` to `τ ⊗ F` with letters in
`Q`, where `Y'` are representations of `𝔤𝔩(S')` of the contravariant types `ν`, for the Young diagrams `ν` such that
`ν/m` is a horizontal strip. The set `Q` contains all letters of `P` that do not belong to the block. -/
theorem dimLE_colStep (τ : GlRep K p J) (κ : J → ℤ) {δ : Fin (n + k) ⊕ (I ⊕ I) → ℤ → ℤ}
    {P Q : Set ((Fin (n + k) ⊕ (I ⊕ I)) × ℤ)} {D m₀ : ℤ} (hδ : ∀ i ∈ S', δ (colLetter n i) m₀ = D + Γ' i)
    (hP : ∀ x ∈ P, x.2 < 0) (hPQ : ∀ x ∈ P, (∀ i ∈ S', x ≠ (colLetter n i, m₀)) → x ∈ Q)
    (h : ∀ ν, IsHorizontalStrip m ν → ∀ (d : ℕ) (Y' : GlRep K (setPar p S') (Fin d)), Y'.IsContravariant ν →
      DimLE (srcWeightMaps (lineOp (n + k) τ) (modeEnergy (n + k) p δ κ) (tensorIn _ (letterSpan _ Q))
        (setInner hS Y') (gapWeight (fun i => Γ' i.1) Y') (w - D * ((ν.card : ℤ) - m.card))) (A' ν))
    (he : ∃ e : (Σ ν : {ν // IsHorizontalStrip m ν}, A' ν) → A, Function.Injective e) :
    DimLE (srcWeightMaps (lineOp (n + k) τ) (modeEnergy (n + k) p δ κ) (tensorIn _ (letterSpan _ P))
      (setInner hS Y) (gapWeight (fun i => Γ' i.1) Y) w) A := by
  have : CharZero K := algebraRat.charZero K
  have := fun b => Fintype.ofFinite (SymIndex (setPar p S') b)
  obtain ⟨C, hC⟩ := exists_isSeparation_cols (K := K) (p := p) hS δ hP hPQ
  choose T hT d Y' hY' g hg using fun b => exists_dual_sym_tensor hY b
  obtain ⟨e, he⟩ := he
  refine DimLE.of_srcIsSeparation hC (A' := fun b => Σ ν : T b, A' ν) (fun b => ?_)
    ⟨fun x => e ⟨⟨x.2.1, (hT x.1 _ x.2.1.2).1⟩, x.2.2⟩, he.comp ?_⟩
  · -- the transposition of the factor `Sym^b(V_{S'})` and the Pieri rule for `𝔤𝔩(S')`
    refine DimLE.of_srcTranspose (S := setInner hS (sym K (setPar p S') b))
      (κS := fun s => ∑ i, (s.1 i : ℤ) * δ (colLetter n i.1) m₀)
      (DimLE.of_srcSum (Y := fun ν => setInner hS (Y' b ν)) (g b)
        ⟨fun x v => (hg b).map_op (innerRow hS x.1, innerRow hS x.2) v, (hg b).map_sign⟩
        (κ' := fun ν => gapWeight (fun i => Γ' i.1) (Y' b ν)) (c := fun _ => -(D * b)) (fun u s => ?_)
        (A' := fun ν => A' ν) (fun ν => ?_) ⟨id, Function.injective_id⟩)
    · -- the vector `s^* ⊗ u_j` has the weight `gapWeight Γ' (s^* ⊗ u_j) - D b`
      have h1 : ∀ x : SymIndex (setPar p S') b × J', gapWeight (fun i : S' => Γ' i.1) Y x.2 -
          ∑ i, (x.1.1 i : ℤ) * δ (colLetter n i.1) m₀ =
            gapWeight (fun i : S' => Γ' i.1) ((sym K (setPar p S') b).dual.tensor Y) x + -(D * b) := by
        rintro ⟨s, j⟩
        have h2 : ∀ i, ((sym K (setPar p S') b).dual.tensor Y).wt (s, j) i = Y.wt j i - s.1 i := fun i => by
          change -(sym K (setPar p S') b).wt s i + Y.wt j i = _
          rw [sym_wt]
          ring
        have h3 : (b : ℤ) = ∑ i, (s.1 i : ℤ) := by rw [← Nat.cast_sum, s.2.2]
        dsimp only
        rw [gapWeight, gapWeight, h3, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h2, hδ i.1 i.2]
        ring
      have h2 : wtOp K (fun x : SymIndex (setPar p S') b × J' => gapWeight (fun i : S' => Γ' i.1) Y x.2 -
          ∑ i, (x.1.1 i : ℤ) * δ (colLetter n i.1) m₀) u =
            wtOp K (gapWeight (fun i : S' => Γ' i.1) ((sym K (setPar p S') b).dual.tensor Y)) u +
              ((-(D * b) : ℤ) : K) • u := by
        ext x
        rw [wtOp_apply, Finsupp.add_apply, wtOp_apply, Finsupp.smul_apply, smul_eq_mul, ← add_mul, ← Int.cast_add,
          h1]
      rw [h2, map_add, map_smul]
      have h3 := map_wtOp_gapWeight (fun i : S' => Γ' i.1) (hg b).map_op u
      rw [LinearEquiv.coe_coe] at h3
      rw [h3, Finsupp.add_apply, wtOp_apply, Finsupp.smul_apply, smul_eq_mul, ← add_mul, ← Int.cast_add]
      rfl
    · have h1 : ((ν : YoungDiagram).card : ℤ) - m.card = b := by rw [(hT b ν ν.2).2]; push_cast; ring
      have h2 := h ν (hT b ν ν.2).1 _ (Y' b ν) (hY' b ν)
      rwa [h1, sub_eq_add_neg] at h2
  · rintro ⟨b, ⟨ν, hν⟩, x⟩ ⟨b', ⟨ν', hν'⟩, x'⟩ h1
    obtain ⟨h2, h3⟩ := Sigma.mk.inj_iff.mp h1
    obtain rfl : ν = ν' := congrArg Subtype.val h2
    obtain rfl : b = b' := by
      have h4 := (hT b ν hν).2
      have h5 := (hT b' ν hν').2
      omega
    obtain rfl := eq_of_heq h3
    rfl

omit [Fintype I] in
/-- **The step for a row `r < k` of the source.** Let `S'` consist of the row `r` of the block and of the rows in
`S''`, and let `Y` be a representation of `𝔤𝔩(S')` of contravariant type `m` with the weights `gapWeight Γ' Y`. The
equivariant maps of the weight `w` from `Y` are bounded by those of the weights `w - Γ'(r) (|m| - |ν|)` from
representations `Y'` of `𝔤𝔩(S'')` of the contravariant types `ν` with the weights `gapWeight Γ' Y'`, for the Young
diagrams `ν` such that `m/ν` is a horizontal strip. The target plays no role. -/
theorem dimLE_srcBranchStep {T : Type*} [AddCommGroup T] [Module K T] {O : I × I → Module.End K T}
    {E : Module.End K T} {P : Submodule K T} {S'' : Finset (Row k I)} (hS'' : ∀ a, (.inr a : Row k I) ∈ S'')
    {r : Fin k} (hr : (.inl r : Row k I) ∈ S') (hSS : ∀ i, i ∈ S'' ↔ i ≠ .inl r ∧ i ∈ S')
    (h : ∀ ν, IsHorizontalStrip ν m → ∀ (d : ℕ) (Y' : GlRep K (setPar p S'') (Fin d)), Y'.IsContravariant ν →
      DimLE (srcWeightMaps O E P (setInner hS'' Y') (gapWeight (fun i => Γ' i.1) Y')
        (w - Γ' (.inl r) * ((m.card : ℤ) - ν.card))) (A' ν))
    (he : ∃ e : (Σ ν : {ν // IsHorizontalStrip ν m}, A' ν) → A, Function.Injective e) :
    DimLE (srcWeightMaps O E P (setInner hS Y) (gapWeight (fun i => Γ' i.1) Y) w) A := by
  have : CharZero K := algebraRat.charZero K
  -- the inclusion of the smaller set of rows
  let e₀ : S'' → S' := fun i => ⟨i.1, ((hSS i.1).mp i.2).2⟩
  have he₀ : Function.Injective e₀ := fun i j hij => Subtype.ext (congrArg (fun x : S' => x.1) hij)
  let z : S' := ⟨.inl r, hr⟩
  have hz : ∀ i, i ≠ z ↔ i ∈ Set.range e₀ := fun i => by
    refine ⟨fun hi => ⟨⟨i.1, (hSS i.1).mpr ⟨fun h => hi (Subtype.ext h), i.2⟩⟩, rfl⟩, ?_⟩
    rintro ⟨i, rfl⟩ h1
    exact ((hSS i.1).mp i.2).1 (congrArg Subtype.val h1)
  obtain ⟨T, hT, d, Y', Φ, hY', hΦ, hE⟩ := hY.restrict he₀ hz rfl
  obtain ⟨e, he⟩ := he
  refine DimLE.of_srcSum (N := T) (Y := fun ν => setInner hS'' (Y' ν)) Φ
    ⟨fun x v => hΦ.map_op (innerRow hS'' x.1, innerRow hS'' x.2) v, hΦ.map_sign⟩
    (κ' := fun ν => gapWeight (fun i => Γ' i.1) (Y' ν))
    (c := fun ν => -(Γ' (.inl r) * ((m.card : ℤ) - (ν : YoungDiagram).card))) (fun u x => ?_) (fun ν => ?_)
    (A' := fun ν : T => A' ν) ⟨fun x => e ⟨⟨x.1, hT _ x.1.2⟩, x.2⟩, he.comp ?_⟩
  · -- the operator of the weight is the sum of the part for the row `r` and of the part for the other rows
    have h1 : wtOp K (gapWeight (fun i : S' => Γ' i.1) Y) u = (Γ' (.inl r) : K) • Y.op (z, z) u +
        ∑ i : S'', (Γ' i.1 : K) • Y.op (e₀ i, e₀ i) u := by
      have h2 : (Finset.univ : Finset S') = insert z (Finset.univ.image e₀) := by
        refine Finset.ext fun i => ⟨fun _ => ?_, fun _ => Finset.mem_univ i⟩
        by_cases hi : i = z
        · exact Finset.mem_insert.mpr (Or.inl hi)
        · obtain ⟨j, hj⟩ := (hz i).mp hi
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
      have h3 : z ∉ Finset.univ.image e₀ := fun h => by
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
        exact (hz z).mpr ⟨j, hj⟩ rfl
      rw [wtOp_gapWeight, h2, Finset.sum_insert h3, Finset.sum_image fun i _ j _ h => he₀ h]
    have h2 : Φ (∑ i : S'', (Γ' i.1 : K) • Y.op (e₀ i, e₀ i) u) =
        wtOp K (gapWeight (fun i : S'' => Γ' i.1) (sigma Y')) (Φ u) := by
      rw [wtOp_gapWeight, map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul Φ _ _).trans (congrArg _ (hΦ.map_op (i, i) u))
    rw [h1, map_add, map_smul, h2, Finsupp.add_apply, Finsupp.smul_apply, wtOp_apply, hE, smul_eq_mul]
    change _ + (gapWeight (fun i : S'' => Γ' i.1) (Y' x.1) x.2 : K) * _ = _
    push_cast
    ring
  · rw [← sub_eq_add_neg]
    exact h ν (hT ν ν.2) _ (Y' ν) (hY' ν)
  · rintro ⟨⟨ν, hν⟩, x⟩ ⟨⟨ν', hν'⟩, x'⟩ h1
    obtain ⟨h2, h3⟩ := Sigma.mk.inj_iff.mp h1
    obtain rfl : ν = ν' := congrArg Subtype.val h2
    obtain rfl := eq_of_heq h3
    rfl

end Steps

end Hook

end W1Infinity.BRST
