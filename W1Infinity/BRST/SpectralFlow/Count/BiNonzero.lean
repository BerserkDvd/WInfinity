module

public import W1Infinity.BRST.SpectralFlow.Count.BiCount
public import W1Infinity.BRST.SpectralFlow.Count.FlowNonvanishing

/-!
# Equivariant maps of the two-sided table that are not zero

Let `k = 0`, so that the two-sided table of `W1Infinity.BRST.SpectralFlow.Count.BiCount` has no right block: the
letters are `t_s₍₋ᵢ₎`, `s < n`, if `γ_s + i` is not a gap, `x_a₍₋w₋₁₎` if the weight `w ≥ 0` is not a gap, and all
`y_a₍₋ᵢ₎`, `i ≥ 1`. Let `ρ` be a representation of `𝔤𝔩(M+n|L)` of contravariant type `l`, and let `σ` be a
representation of `𝔤𝔩(M|L)` of contravariant type `m`. This file shows that the equivariant maps of the table are not
zero for some weight, and it turns such a map into a nonzero equivariant map from `σ ⊗ (t · str)` to another space, with
the sign operator of `σ`.

* `srcBlockWeight_zero`, `biMaps_zero`: for `k = 0` the basis vectors of the source have the weight zero, and `biMaps`
  is the space `weightMaps` of the equivariant maps of the weight `w`.
* `isContravariant_innerRep_zero`: for `k = 0` the restriction of `σ` to `𝔤𝔩(I)` has the same contravariant type.
* `biShift g N`: the linear map from the algebra of all letters to the algebra of the letters of the table that
  replaces `t_s₍ₘ₎` by `t_s₍ₘ₋₍N-γ_s₎₎`, `x_a₍ₘ₎` by `x_a₍ₘ₋N₋₁₎` and keeps the letters `y_a`. If `N` is at least
  as large as all gaps, then it is injective (`biShift_injective`, `map_biShift_injective`), and its values are
  polynomials in the letters of the table whose letters `x_a` have weights at least `N + 1` (`biShift_mem`, with the
  set of letters `biModesAbove`).
* `exists_biMaps_ne_bot_of_gaps`: **for every function `g` of gaps and every number `c` there is an equivariant map of
  the table of some weight that is not zero and whose letters `x_a` have weights at least `c`.** No property of `g`
  is needed.
* `exists_biMaps_ne_bot`: **for every Young diagram `ν` there is a weight `w` with
  `biMaps (leftFlow ν n 0) (rightFlow ν n 0) ρ σ w ≠ ⊥`.**
* `comp_signOp_mem_weightMaps`, `comp_signOp_ne_zero`: let `Λ : T → T'` satisfy
  `O'_x Λ = (-1)^{r|x|} Λ O_x + t str(E_x) Λ` and `E' Λ = Λ E + c Λ`. For an equivariant map `f` of the weight `w`
  the map `Λ ∘ f ∘ s^r` is an equivariant map of the weight `w + c` from `σ ⊗ (t · str)`, where the sign operator
  `s^r` multiplies the basis vector `j` of `σ` by `(-1)^{r|j|}`. It is not zero if `f` is not zero and `Λ` is
  injective on the values of `f`.
* `map_signOp_lineOp`, `map_signOp_modeEnergy`, `map_signOp_eq_zero`: the map `Λ = s^r ⊗ L`,
  `u ⊗ f ↦ (-1)^{r|u|} u ⊗ L f`, satisfies these conditions if `L` does so on the second factor:
  `D'_x L = (-1)^{r|x|} L E_x + t str(E_x) L` and `deg' L = L deg + c L`. It is injective on `ρ ⊗ Q` if `L` is
  injective on `Q`.
* `exists_comp_signOp_mem_weightMaps`, `exists_map_signOp_comp_mem_weightMaps`: **with the map of
  `exists_biMaps_ne_bot_of_gaps` this gives a nonzero equivariant map of the weight `w + c` from `σ ⊗ (t · str)`**, if
  `Λ`, respectively `L`, is injective on the polynomials whose letters `x_a` have weights at least `c₀`.

*Proof of `exists_biMaps_ne_bot_of_gaps`.* By `exists_hook_family` there is an equivariant map `Φ` from `σ` to
`ρ ⊗ F₀` that is not zero, where `F₀` is the algebra of all letters. Let `N` be the sum of the gaps and of `c`. The
map `biShift g N` commutes with the matrix units (`lineShift_lineDer`), it is injective, and it maps every letter to a
letter of the table: the new letter `t_s₍ₘ'₎`, `m' = m - (N - γ_s)`, has `γ_s - m' = N - m > γ_r` for all `r`, the new
letter `x_a₍ₘ₋N₋₁₎` has the weight `N - m ≥ N + 1`, which is larger than all gaps and than `c`, and the letters `y_a`
have no condition for `k = 0`. So the composition is an equivariant map of the table that is not zero. The operator of
the weight commutes with `𝔤𝔩(M|L)`, so one of the components of a definite weight is not zero
(`exists_weightMaps_ne_bot`). This is the proof of `exists_flowMaps_ne_bot` without the letters `y_a` of small modes
and without the supertrace.

*The sign operator.* An example of `L` is an equivariant renaming of the letters followed by the multiplication by a
vector `v` of the parity `r` on which the matrix units act by `E_x v = t str(E_x) v`. Then
`D'_x L = (-1)^{r|x|} L E_x + t str(E_x) L` by the Leibniz rule, so `Λ ∘ f` commutes with the odd matrix units only up
to the sign `(-1)^r`. The sign operator of the source corrects this: `E_x s^r = (-1)^{r|x|} s^r E_x`. The sign
`(-1)^{r|u|}` of `Λ` is the sign of the multiplication by a letter in `letterOp`; with it the action of `E_x` on the
first factor also commutes with `Λ` up to `(-1)^{r|x|}`. For the modules with the twist, `v` would be the product over
the modes `m = 1, …, α` of the inverses of the even letters of the mode `-m` and of the odd letters of this mode, which
are not inverted. It would have the parity `αL` and the weight `c = (M - L)α(α - 1)/2`, with `t = -α`, and the
renaming would be defined on the letters other than the letters `x_a` of weights smaller than `α`, so `c₀ = α`. This
application is not made in the library: the line spaces with the twist are compared with the table through their
leading map instead (`nonempty_twistLineWeight_equiv_biMaps`, `twistLineWeight_ne_bot_of_biMaps`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

/-! ### The table for `k = 0` -/

section Zero

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {J J' : Type*}

omit [Algebra ℚ K] [Fintype I] in
/-- **For `k = 0` the basis vectors of the source have the weight zero**, because the weight is a sum over the rows of
the right block. -/
theorem srcBlockWeight_zero (g' : Fin 0 → ℕ) (σ : GlRep K (rowParity (n := 0) p) J') :
    srcBlockWeight g' σ = fun _ => 0 :=
  funext fun j => by simp [srcBlockWeight]

omit [Fintype I] in
/-- **The equivariant maps of the table for `k = 0`** are the equivariant maps of the weight `w` from the restriction
of `σ` to `𝔤𝔩(I)` to `ρ ⊗ F`. -/
theorem biMaps_zero (g : Fin n → ℕ) (g' : Fin 0 → ℕ) (ρ : GlRep K (rowParity (n := n) p) J)
    (σ : GlRep K (rowParity (n := 0) p) J') (w : ℤ) :
    biMaps g g' ρ σ w = weightMaps (lineOp (n + 0) (innerRep ρ))
      (modeEnergy (n + 0) p (biFreeDeg I) (flowBlockWeight g ρ)) (tensorIn _ (letterSpan _ (biModes I g g')))
        (innerRep σ) w := by
  rw [biMaps, srcBlockWeight_zero, srcWeightMaps_const, Int.add_zero]

omit [Algebra ℚ K] [Fintype I] in
/-- **For `k = 0` the restriction to `𝔤𝔩(I)` has the same contravariant type**: the index set `Fin 0 ⊕ I` of the rows
is `I`. -/
theorem isContravariant_innerRep_zero {σ : GlRep K (rowParity (n := 0) p) J'} {m : YoungDiagram} :
    (innerRep σ).IsContravariant m ↔ σ.IsContravariant m := by
  -- the restriction along `I → Fin 0 ⊕ I` is the change of the names along the bijection `I ≃ Fin 0 ⊕ I`
  exact isContravariant_relabel (ρ := σ) (p' := p) (Equiv.emptySum (Fin 0) I).symm fun _ => rfl

end Zero

/-! ### The shift of the letters into the table -/

section Shift

variable (K : Type*) [Field K] [Algebra ℚ K] {I : Type*} {n k : ℕ} (p : I → Parity)

variable (I) in
/-- **The letters of the two-sided table whose letters `x_a` have weights at least `c`**: the letters `x_a₍₋w₋₁₎` of
`biModes` with `w ≥ c`, and all letters `t_j`, `t̄_r` and `y_a` of `biModes`. -/
def biModesAbove (g : Fin n → ℕ) (g' : Fin k → ℕ) (c : ℕ) : Set ((Fin (n + k) ⊕ (I ⊕ I)) × ℤ) :=
  {x | x ∈ biModes I g g' ∧ ∀ a, x.1 = .inr (.inl a) → (c : ℤ) ≤ -x.2 - 1}

/-- The letters of `biModesAbove` are letters of the table. -/
theorem biModesAbove_subset (g : Fin n → ℕ) (g' : Fin k → ℕ) (c : ℕ) : biModesAbove I g g' c ⊆ biModes I g g' :=
  fun _ hx => hx.1

variable (g : Fin n → ℕ) (N : ℕ)

/-- **The shift of the letters into the table for `k = 0`**: the linear map from the algebra of all letters to the
algebra of the letters of the two-sided table that replaces `t_s₍ₘ₎` by `t_s₍ₘ₋₍N-γ_s₎₎`, `x_a₍ₘ₎` by `x_a₍ₘ₋N₋₁₎`,
and keeps the letters `y_a₍ₘ₎`. -/
def biShift : LineFree K n p →ₗ[K] LineFree K (n + 0) p :=
  lineShift K p (Fin.castAdd 0) (fun s m => m - (N - gap g s)) (fun m => m - (N + 1)) id

/-- The shift commutes with the action of `𝔤𝔩(M|L)` on `τ ⊗ F`. -/
theorem map_biShift_lineOp [DecidableEq I] {J : Type*} (τ : GlRep K p J) (x : I × I)
    (z : (J →₀ K) ⊗[K] LineFree K n p) :
    TensorProduct.map LinearMap.id (biShift K p g N) (lineOp n τ x z) =
      lineOp (n + 0) τ x (TensorProduct.map LinearMap.id (biShift K p g N) z) :=
  map_lineShift_lineOp _ _ _ _ τ x z

variable {g N} (hN : ∀ s, gap g s ≤ N)
include hN

/-- **The shift has a left inverse**, if `N` is at least as large as all gaps: different letters are replaced by
different letters with negative modes. -/
theorem exists_leftInverse_biShift :
    ∃ Λ : LineFree K (n + 0) p →ₗ[K] LineFree K n p, Λ ∘ₗ biShift K p g N = LinearMap.id := by
  obtain ⟨Λ, hΛ⟩ := exists_leftInverse_letterShift (K := K) (par := linePar n p) (par' := linePar (n + 0) p)
    (lineLetter (Fin.castAdd 0)) (lineMode (fun s m => m - (N - gap g s)) (fun m => m - (N + 1)) id)
    (linePar_lineLetter p (Fin.castAdd 0)) (P := {x | x.2 < 0}) (fun x hx => hx) (fun x hx => by
      obtain ⟨s | a | a, m⟩ := x
      · have h1 := hN s
        have h2 : m < 0 := hx
        change m - (N - gap g s : ℤ) < 0
        omega
      · have h2 : m < 0 := hx
        change m - (N + 1 : ℤ) < 0
        omega
      · exact hx) (by
      rintro ⟨s | a | a, m⟩ - ⟨s' | a' | a', m'⟩ - h
      all_goals obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      · obtain rfl : s = s' := Fin.ext (congrArg Fin.val (Sum.inl_injective h1))
        exact Prod.ext rfl (sub_left_injective h2)
      · exact absurd h1 Sum.inl_ne_inr
      · exact absurd h1 Sum.inl_ne_inr
      · exact absurd h1 Sum.inr_ne_inl
      · exact Prod.ext h1 (sub_left_injective h2)
      · exact absurd (Sum.inr_injective h1) Sum.inl_ne_inr
      · exact absurd h1 Sum.inr_ne_inl
      · exact absurd (Sum.inr_injective h1) Sum.inr_ne_inl
      · exact Prod.ext h1 h2)
  have h1 : letterSpan (commOPE K (linePar n p)) {x | x.2 < 0} = ⊤ := Voa.span_word _
  exact ⟨Λ, LinearMap.ext fun f => hΛ f (h1 ▸ Submodule.mem_top)⟩

/-- **The shift is injective**, if `N` is at least as large as all gaps. -/
theorem biShift_injective : Function.Injective (biShift K p g N) := by
  obtain ⟨Λ, hΛ⟩ := exists_leftInverse_biShift K p hN
  exact Function.LeftInverse.injective (g := Λ) fun f => LinearMap.congr_fun hΛ f

/-- **The shift in the second factor of `(J →₀ K) ⊗ F` is injective**, if `N` is at least as large as all gaps. -/
theorem map_biShift_injective {J : Type*} :
    Function.Injective (TensorProduct.map (LinearMap.id : (J →₀ K) →ₗ[K] (J →₀ K)) (biShift K p g N)) := by
  obtain ⟨Λ, hΛ⟩ := exists_leftInverse_biShift K p hN
  refine Function.LeftInverse.injective (g := TensorProduct.map LinearMap.id Λ) fun z => ?_
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp, hΛ, TensorProduct.map_id,
    LinearMap.id_apply]

/-- **The values of the shift are polynomials in the letters of the table** whose letters `x_a` have weights at least
`c`, if `N` is at least as large as all gaps and `c ≤ N + 1`. -/
theorem biShift_mem (g' : Fin 0 → ℕ) {c : ℕ} (hc : c ≤ N + 1) (f : LineFree K n p) :
    biShift K p g N f ∈ letterSpan (commOPE K (linePar (n + 0) p)) (biModesAbove I g g' c) := by
  have h1 : letterSpan (commOPE K (linePar n p)) {x | x.2 < 0} = ⊤ := Voa.span_word _
  refine letterShift_mem (K := K) (lineLetter (Fin.castAdd 0))
    (lineMode (fun s m => m - (N - gap g s)) (fun m => m - (N + 1)) id) (linePar_lineLetter p (Fin.castAdd 0))
    (P := {x | x.2 < 0}) (fun x hx => hx) (fun x hx _ => ?_) (h1 ▸ Submodule.mem_top)
  obtain ⟨s | a | a, m⟩ := x
  · -- the letter `t_s₍ₘ₎` becomes `t_s₍ₘ'₎` with `γ_s - m' = N - m`, larger than all gaps
    have h2 : m < 0 := hx
    have h3 := hN s
    refine ⟨mem_biModes_castAdd.mpr ⟨by change m - (N - gap g s : ℤ) < 0; omega, fun r hr => ?_⟩,
      fun b hb => absurd hb Sum.inl_ne_inr⟩
    have h4 := hN r
    have h5 : (gap g s : ℤ) - (m - (N - gap g s)) = gap g r := hr
    omega
  · -- the letter `x_a₍ₘ₎` becomes `x_a₍ₘ₋N₋₁₎` of the weight `N - m ≥ N + 1`
    have h2 : m < 0 := hx
    refine ⟨⟨by change m - (N + 1 : ℤ) < 0; omega, fun r hr => ?_⟩, fun b _ => ?_⟩
    · have h3 := hN r
      have h4 : -(m - (N + 1 : ℤ)) - 1 = gap g r := hr
      omega
    · change (c : ℤ) ≤ -(m - (N + 1 : ℤ)) - 1
      omega
  · -- the letters `y_a` have no condition for `k = 0`
    exact ⟨⟨hx, fun r => r.elim0⟩, fun b hb => absurd (Sum.inr_injective hb) Sum.inr_ne_inl⟩

end Shift

/-! ### Equivariant maps of the table that are not zero -/

section Nonzero

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type u} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {J J' : Type*}

/-- **Equivariant maps of the table that are not zero, with large weights of the letters `x_a`.** Let `k = 0`, let `g`
be any function of gaps, let `ρ` be a representation of `𝔤𝔩(M+n|L)` of contravariant type `l`, and let the restriction
of `σ` to `𝔤𝔩(I)` be of contravariant type `m`. For every number `c` there is a weight `w` and an equivariant map of the
table of the weight `w` that is not zero and whose values are polynomials in the letters of the table whose letters
`x_a` have weights at least `c`. -/
theorem exists_biMaps_ne_bot_of_gaps (g : Fin n → ℕ) (g' : Fin 0 → ℕ) {ρ : GlRep K (rowParity (n := n) p) J}
    {l m : YoungDiagram} (hρ : ρ.IsContravariant l) {σ : GlRep K (rowParity (n := 0) p) J'}
    (hσ : (innerRep σ).IsContravariant m) (c : ℕ) :
    ∃ w : ℤ, ∃ f ∈ biMaps g g' ρ σ w, f ≠ 0 ∧
      ∀ u, f u ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar (n + 0) p)) (biModesAbove I g g' c)) := by
  have : CharZero K := algebraRat.charZero K
  have := hσ.finite
  -- an equivariant map for the letters without conditions
  obtain ⟨Φ, hΦ, ⟨j, hj⟩, h⟩ := exists_hook_family (e := id) (f := id) Function.injective_id Function.injective_id
    (fun _ => rfl) (fun j => ⟨fun _ a ha => absurd ⟨a, rfl⟩ ha, fun _ => ⟨j, rfl⟩⟩) hρ hσ hρ.inHook hσ.inHook
  have h0 : Φ j ≠ 0 := fun h' => h j hj (by rw [h', map_zero])
  -- the shift of the letters by a number that is larger than all gaps and than `c`
  obtain ⟨N, hN, hc⟩ : ∃ N : ℕ, (∀ s, gap g s ≤ N) ∧ c ≤ N + 1 := ⟨∑ s, gap g s + c, fun s => by
    have := Finset.single_le_sum (fun r _ => Nat.zero_le (gap g r)) (Finset.mem_univ s)
    omega, by omega⟩
  let Φ' : J' → (J →₀ K) ⊗[K] LineFree K (n + 0) p := fun j => TensorProduct.map LinearMap.id (biShift K p g N) (Φ j)
  -- the shifted family is equivariant, its values are polynomials in the letters of the table, and it is not zero
  have h1 : Φ' ∈ equivariantFamilies (lineOp (n + 0) (innerRep ρ)) (innerRep σ) := fun x j => by
    change lineOp (n + 0) (innerRep ρ) x (TensorProduct.map LinearMap.id (biShift K p g N) (Φ j)) =
      Finsupp.linearCombination K (fun j => TensorProduct.map LinearMap.id (biShift K p g N) (Φ j)) _
    rw [← map_biShift_lineOp, hΦ x j, Finsupp.apply_linearCombination]
    rfl
  have h2 : ∀ j, Φ' j ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar (n + 0) p)) (biModesAbove I g g' c)) :=
    fun j => map_mem_tensorIn _ (Q := ⊤) (fun f _ => biShift_mem K p hN g' hc f)
      (mem_tensorIn_iff.mpr fun _ => Submodule.mem_top)
  have h3 : Φ' ≠ 0 := fun h' => h0 (map_biShift_injective K p hN (by
    rw [map_zero]
    exact congrFun h' j))
  -- a component of a definite weight
  have h4 := modeEnergy_letterSpan (K := K) (p := p) (n := n + 0) (δ := biFreeDeg I) (flowBlockWeight g ρ)
    (biModesAbove I g g' c)
  obtain ⟨w, hw⟩ := exists_weightMaps_ne_bot (modeEnergy_lineOp (fun _ _ => rfl) (fun _ _ => rfl)
    (wtOp_flowBlockWeight_op ρ)) h4.1 h4.2 h1 h2 h3
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).mp hw
  refine ⟨w, f, ?_, hf0, hf.2.2⟩
  rw [biMaps_zero]
  exact weightMaps_mono (biModesAbove_subset g g' c) hf

/-- **The equivariant maps of the two-sided table for `k = 0` are not zero for some weight.** Let `ν` be a
Young diagram, let `ρ` be a representation of `𝔤𝔩(M+n|L)` of contravariant type `l`, and let the restriction of `σ` to
`𝔤𝔩(I)` be of contravariant type `m` (for `k = 0` this is the contravariant type of `σ`,
`isContravariant_innerRep_zero`). Then there is a weight `w` such that the space of the equivariant maps of the weight
`w` of the table with the gaps of `leftFlow ν n 0` is not zero. -/
theorem exists_biMaps_ne_bot (ν : YoungDiagram) {ρ : GlRep K (rowParity (n := n) p) J} {l m : YoungDiagram}
    (hρ : ρ.IsContravariant l) {σ : GlRep K (rowParity (n := 0) p) J'} (hσ : (innerRep σ).IsContravariant m) :
    ∃ w : ℤ, biMaps (leftFlow ν n 0) (rightFlow ν n 0) ρ σ w ≠ ⊥ := by
  obtain ⟨w, f, hf, hf0, -⟩ := exists_biMaps_ne_bot_of_gaps (leftFlow ν n 0) (rightFlow ν n 0) hρ hσ 0
  exact ⟨w, (Submodule.ne_bot_iff _).mpr ⟨f, hf, hf0⟩⟩

end Nonzero

/-! ### Composition with the sign operator of the source -/

section Sign

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {p : I → Parity} {J' T T' : Type*} [AddCommGroup T]
  [Module K T] [AddCommGroup T'] [Module K T'] {O : I × I → Module.End K T} {E : Module.End K T}
  {P : Submodule K T} {O' : I × I → Module.End K T'} {E' : Module.End K T'} {P' : Submodule K T'}
  {σ : GlRep K p J'} {Λ : T →ₗ[K] T'}

/-- **Composition with a map that commutes with the matrix units up to a sign and a supertrace, and with the sign
operator of the source.** Let `Λ : T → T'` be a linear map that maps `P` to `P'`, such that on `P` the matrix unit
`E_x`, `x = (a, b)`, satisfies `O'_x Λ = (-1)^{r(|a|+|b|)} Λ O_x + t str(E_x) Λ`, and the weights satisfy
`E' Λ = Λ E + c Λ`. If `f` is an equivariant map of the weight `w` from `σ` with values in `P`, then `Λ ∘ f ∘ s^r` is
an equivariant map of the weight `w + c` from `σ ⊗ (t · str)` with values in `P'`. Here the sign operator `s^r`
multiplies the basis vector `j` of `σ` by `(-1)^{r|j|}`. Without it the composition would anticommute with the odd
matrix units if `r` is odd. -/
theorem comp_signOp_mem_weightMaps (r : Parity) (t c : ℤ)
    (hO : ∀ x, ∀ z ∈ P, O' x (Λ z) = Parity.koszulSign K r (p x.1 + p x.2) • Λ (O x z) + ((t : K) * strace p x) • Λ z)
    (hE : ∀ z ∈ P, E' (Λ z) = Λ (E z) + (c : K) • Λ z) (hP : ∀ z ∈ P, Λ z ∈ P') {w : ℤ}
    {f : (J' →₀ K) →ₗ[K] T} (hf : f ∈ weightMaps O E P σ w) :
    Λ ∘ₗ f ∘ₗ σ.signOp r ∈ weightMaps O' E' P' (σ.addStr t) (w + c) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨fun x u => ?_, fun u => ?_, fun u => hP _ (h3 _)⟩
  · -- the sign of the matrix unit on the source cancels the sign of `Λ`
    have h4 := h1 x (σ.signOp r u)
    rw [σ.op_signOp, map_smul] at h4
    simp only [LinearMap.comp_apply, addStr_op, map_add, map_smul]
    rw [hO x _ (h3 _), ← h4, map_smul, smul_smul, Parity.koszulSign_mul_self, one_smul]
  · simp only [LinearMap.comp_apply]
    rw [hE _ (h3 _), h2, map_smul, Int.cast_add, add_smul]

/-- The composition `Λ ∘ f ∘ s^r` is not zero, if `f` is not zero, its values belong to `P`, and only the zero vector of
`P` is mapped to zero by `Λ`: the sign operator is invertible. -/
theorem comp_signOp_ne_zero (r : Parity) (hΛ : ∀ z ∈ P, Λ z = 0 → z = 0) {f : (J' →₀ K) →ₗ[K] T}
    (hf : ∀ u, f u ∈ P) (h0 : f ≠ 0) : Λ ∘ₗ f ∘ₗ σ.signOp r ≠ 0 := fun h => h0 (LinearMap.ext fun u => by
  have h1 := LinearMap.congr_fun h (σ.signOp r u)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, signOp_self, LinearMap.zero_apply] at h1
  exact hΛ _ (hf u) h1)

end Sign

/-! ### Maps of the second factor with the Koszul sign -/

section Koszul

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity} {J : Type*}
  (τ : GlRep K p J) {F' : Type*} [AddCommGroup F'] [Module K F'] {L : LineFree K n p →ₗ[K] F'} (r : Parity)

omit [Algebra ℚ K] in
/-- The supertrace of an odd matrix unit is zero. -/
theorem strace_eq_zero_of_odd {x : I × I} (hx : p x.1 + p x.2 = .odd) : strace p x = (0 : K) := by
  refine ite_eq_right fun h => absurd hx ?_
  rw [h, Parity.add_self]
  decide

/-- **The multiplication in the second factor with the Koszul sign and the matrix units.** Let `D'_x` be operators on a
space `F'`, and let the matrix unit `E_x` act on `τ ⊗ F'` by `E_x(u ⊗ v) = E_x u ⊗ v + (-1)^{|x||u|} u ⊗ D'_x v`, as
`lineOp` does on `τ ⊗ F`. Let `L : F → F'` satisfy `D'_x L = (-1)^{r|x|} L E_x + χ_x L`, where `χ_x = 0` for the odd
matrix units; for example, `L` is an equivariant map followed by the multiplication by a vector `v` of the parity `r`
with `D'_x v = χ_x v`. Then the map `u ⊗ f ↦ (-1)^{r|u|} u ⊗ L f` satisfies `E_x Λ = (-1)^{r|x|} Λ E_x + χ_x Λ`. The
sign `(-1)^{r|u|}` is that of `letterOp`. -/
theorem map_signOp_lineOp {D' : I × I → Module.End K F'} {χ : I × I → K} (hχ : ∀ x, p x.1 + p x.2 = .odd → χ x = 0)
    (hL : ∀ x f, D' x (L f) = Parity.koszulSign K r (p x.1 + p x.2) • L (lineDer K n p x f) + χ x • L f) (x : I × I)
    (z : (J →₀ K) ⊗[K] LineFree K n p) :
    (TensorProduct.map (τ.op x) LinearMap.id + TensorProduct.map (τ.signOp (p x.1 + p x.2)) (D' x) :
        Module.End K ((J →₀ K) ⊗[K] F')) (TensorProduct.map (τ.signOp r) L z) =
      Parity.koszulSign K r (p x.1 + p x.2) • TensorProduct.map (τ.signOp r) L (lineOp n τ x z) +
        χ x • TensorProduct.map (τ.signOp r) L z := by
  induction z using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz, smul_add]; abel
  | tmul u f =>
    -- the last term: `χ_x = 0` for odd `x`, and the sign operator of an even parity is the identity
    have h1 : τ.signOp (p x.1 + p x.2) (τ.signOp r u) ⊗ₜ[K] (χ x • L f) = χ x • (τ.signOp r u ⊗ₜ[K] L f) := by
      rw [TensorProduct.tmul_smul]
      rcases h : p x.1 + p x.2 with _ | _
      · rw [signOp_even]
      · rw [hχ x h, zero_smul, zero_smul]
    rw [TensorProduct.map_tmul, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      hL, lineOp_tmul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, τ.op_signOp, TensorProduct.tmul_add, h1,
      TensorProduct.tmul_smul, τ.signOp_signOp, τ.signOp_signOp, Parity.add_comm r, ← TensorProduct.smul_tmul',
      smul_add, add_assoc]

/-- **The multiplication in the second factor with the Koszul sign and the weights.** Let `deg'` be an operator on `F'`
with `deg' L = L deg + c L`, where `deg` is the operator of the weight of the letters. Then the map
`u ⊗ f ↦ (-1)^{r|u|} u ⊗ L f` maps the weight `modeEnergy` on `τ ⊗ F` to the weight `wt(u) + deg'` on `τ ⊗ F'`, plus
`c`. -/
theorem map_signOp_modeEnergy {δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ} (k : J → ℤ) {deg' : Module.End K F'} (c : ℤ)
    (hL : ∀ f, deg' (L f) = L (degOp (commOPE_isDegree δ) f) + (c : K) • L f) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    (TensorProduct.map (wtOp K k) LinearMap.id + TensorProduct.map LinearMap.id deg' :
        Module.End K ((J →₀ K) ⊗[K] F')) (TensorProduct.map (τ.signOp r) L z) =
      TensorProduct.map (τ.signOp r) L (modeEnergy n p δ k z) + (c : K) • TensorProduct.map (τ.signOp r) L z := by
  induction z using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz, smul_add]; abel
  | tmul u f =>
    rw [TensorProduct.map_tmul, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.id_apply, hL, wtOp_signOp, modeEnergy_tmul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.tmul_add, TensorProduct.tmul_smul, add_assoc]

/-- **The multiplication in the second factor with the Koszul sign is injective** on `τ ⊗ Q`, if `L` is injective on
the subspace `Q`. -/
theorem map_signOp_eq_zero {Q : Submodule K (LineFree K n p)} (hL : ∀ f ∈ Q, L f = 0 → f = 0)
    {z : (J →₀ K) ⊗[K] LineFree K n p} (hz : z ∈ tensorIn (J →₀ K) Q) (h : TensorProduct.map (τ.signOp r) L z = 0) :
    z = 0 := by
  -- the components of the image are the images of the components, up to a sign
  have h1 : ∀ i (z : (J →₀ K) ⊗[K] LineFree K n p), tensorCoord i (TensorProduct.map (τ.signOp r) L z) =
      Parity.koszulSign K r (τ.par i) • L (tensorCoord i z) := fun i z => by
    induction z using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add, smul_add]
    | tmul u f => rw [TensorProduct.map_tmul, tensorCoord_tmul, tensorCoord_tmul, τ.signOp_apply, map_smul,
        smul_smul, mul_smul]
  refine eq_zero_of_tensorCoord fun i => hL _ (mem_tensorIn_iff.mp hz i) ?_
  have h2 := h1 i z
  rw [h, map_zero] at h2
  have h3 := congrArg (Parity.koszulSign K r (τ.par i) • ·) h2
  simp only [smul_zero, smul_smul, Parity.koszulSign_mul_self, one_smul] at h3
  exact h3.symm

end Koszul

/-! ### The explicit nonzero map with the sign operator -/

section Explicit

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type u} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {J J' : Type*} (g : Fin n → ℕ) (g' : Fin 0 → ℕ) {ρ : GlRep K (rowParity (n := n) p) J} {l m : YoungDiagram}
  (hρ : ρ.IsContravariant l) {σ : GlRep K (rowParity (n := 0) p) J'} (hσ : (innerRep σ).IsContravariant m) (c₀ : ℕ)
include hρ hσ

/-- **A nonzero equivariant map from `σ ⊗ (t · str)` that is obtained from the table.** Let `k = 0`, let `ρ` be of
contravariant type `l`, let the restriction of `σ` to `𝔤𝔩(I)` be of contravariant type `m`, and let `c₀` be a number.
Let `P₀` be a subspace of `ρ ⊗ F` that contains the polynomials in the letters of the table whose letters `x_a` have
weights at least `c₀`, and let `Λ` be a linear map from `ρ ⊗ F` to a space `T'` with operators `O'_x` and `E'` such
that on `P₀` the matrix units satisfy `O'_x Λ = (-1)^{r|x|} Λ E_x + t str(E_x) Λ`, the weights satisfy
`E' Λ = Λ E + c Λ`, the values belong to `P'`, and only the zero vector is mapped to zero. Then there are a weight `w`
and an equivariant map `f ≠ 0` of the table of the weight `w`, with values in these polynomials, such that `Λ ∘ f ∘ s^r`
is an equivariant map of the weight `w + c` from `σ ⊗ (t · str)` to `T'` with values in `P'` that is not zero. -/
theorem exists_comp_signOp_mem_weightMaps {P₀ : Submodule K ((J →₀ K) ⊗[K] LineFree K (n + 0) p)}
    (hP₀ : tensorIn (J →₀ K) (letterSpan (commOPE K (linePar (n + 0) p)) (biModesAbove I g g' c₀)) ≤ P₀)
    {T' : Type*} [AddCommGroup T'] [Module K T'] {O' : I × I → Module.End K T'} {E' : Module.End K T'}
    {P' : Submodule K T'} {Λ : (J →₀ K) ⊗[K] LineFree K (n + 0) p →ₗ[K] T'} (r : Parity) (t c : ℤ)
    (hO : ∀ x, ∀ z ∈ P₀, O' x (Λ z) =
      Parity.koszulSign K r (p x.1 + p x.2) • Λ (lineOp (n + 0) (innerRep ρ) x z) + ((t : K) * strace p x) • Λ z)
    (hE : ∀ z ∈ P₀, E' (Λ z) = Λ (modeEnergy (n + 0) p (biFreeDeg I) (flowBlockWeight g ρ) z) + (c : K) • Λ z)
    (hP : ∀ z ∈ P₀, Λ z ∈ P') (hΛ : ∀ z ∈ P₀, Λ z = 0 → z = 0) :
    ∃ w : ℤ, ∃ f ∈ biMaps g g' ρ σ w, f ≠ 0 ∧
      (∀ u, f u ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar (n + 0) p)) (biModesAbove I g g' c₀))) ∧
        Λ ∘ₗ f ∘ₗ (innerRep σ).signOp r ∈ weightMaps O' E' P' ((innerRep σ).addStr t) (w + c) ∧
          Λ ∘ₗ f ∘ₗ (innerRep σ).signOp r ≠ 0 := by
  obtain ⟨w, f, hf, hf0, hfP⟩ := exists_biMaps_ne_bot_of_gaps g g' hρ hσ c₀
  have hf' := hf
  rw [biMaps_zero] at hf'
  have h1 : f ∈ weightMaps (T := (J →₀ K) ⊗[K] LineFree K (n + 0) p) (lineOp (n + 0) (innerRep ρ))
      (modeEnergy (n + 0) p (biFreeDeg I) (flowBlockWeight g ρ)) P₀ (innerRep σ) w :=
    ⟨hf'.1, hf'.2.1, fun u => hP₀ (hfP u)⟩
  exact ⟨w, f, hf, hf0, hfP, comp_signOp_mem_weightMaps r t c hO hE hP h1,
    comp_signOp_ne_zero (T := (J →₀ K) ⊗[K] LineFree K (n + 0) p) (T' := T') (Λ := Λ) (σ := innerRep σ) r hΛ
      (fun u => hP₀ (hfP u)) hf0⟩

/-- **The nonzero equivariant map for a multiplication in the second factor.** Let `F'` be a space with operators `D'_x`
for the matrix units and an operator `deg'` of the weight, and let `L : F → F'` be a linear map with
`D'_x L = (-1)^{r|x|} L E_x + t str(E_x) L` and `deg' L = L deg + c L`, which is injective on the polynomials in the
letters of the table whose letters `x_a` have weights at least `c₀`. On `ρ ⊗ F'` the matrix unit `E_x` acts by
`E_x(u ⊗ v) = E_x u ⊗ v + (-1)^{|x||u|} u ⊗ D'_x v`, and the weight is `wt(u) + deg'`. Then there are a weight `w`
and an equivariant map `f ≠ 0` of the table of the weight `w` such that `(s^r ⊗ L) ∘ f ∘ s^r` is an equivariant map of
the weight `w + c` from `σ ⊗ (t · str)` to `ρ ⊗ F'` that is not zero. Here `(s^r ⊗ L)(u ⊗ f) = (-1)^{r|u|} u ⊗ L f`.
-/
theorem exists_map_signOp_comp_mem_weightMaps {F' : Type*} [AddCommGroup F'] [Module K F']
    {D' : I × I → Module.End K F'} {deg' : Module.End K F'} {L : LineFree K (n + 0) p →ₗ[K] F'} (r : Parity) (t c : ℤ)
    (hL : ∀ x f, D' x (L f) = Parity.koszulSign K r (p x.1 + p x.2) • L (lineDer K (n + 0) p x f) +
      ((t : K) * strace p x) • L f)
    (hdeg : ∀ f, deg' (L f) = L (degOp (commOPE_isDegree (biFreeDeg I)) f) + (c : K) • L f)
    (hinj : ∀ f ∈ letterSpan (commOPE K (linePar (n + 0) p)) (biModesAbove I g g' c₀), L f = 0 → f = 0) :
    ∃ w : ℤ, ∃ f ∈ biMaps g g' ρ σ w, f ≠ 0 ∧
      TensorProduct.map ((innerRep ρ).signOp r) L ∘ₗ f ∘ₗ (innerRep σ).signOp r ∈
        weightMaps (T := (J →₀ K) ⊗[K] F') (fun x => (TensorProduct.map ((innerRep ρ).op x) LinearMap.id +
            TensorProduct.map ((innerRep ρ).signOp (p x.1 + p x.2)) (D' x) : Module.End K ((J →₀ K) ⊗[K] F')))
          (TensorProduct.map (wtOp K (flowBlockWeight g ρ)) LinearMap.id + TensorProduct.map LinearMap.id deg' :
            Module.End K ((J →₀ K) ⊗[K] F')) ⊤ ((innerRep σ).addStr t) (w + c) ∧
        TensorProduct.map ((innerRep ρ).signOp r) L ∘ₗ f ∘ₗ (innerRep σ).signOp r ≠ 0 := by
  obtain ⟨w, f, hf, hf0, -, h1, h2⟩ := exists_comp_signOp_mem_weightMaps g g' hρ hσ c₀ le_rfl
    (T' := (J →₀ K) ⊗[K] F') (O' := fun x => (TensorProduct.map ((innerRep ρ).op x) LinearMap.id +
      TensorProduct.map ((innerRep ρ).signOp (p x.1 + p x.2)) (D' x) : Module.End K ((J →₀ K) ⊗[K] F')))
    (E' := (TensorProduct.map (wtOp K (flowBlockWeight g ρ)) LinearMap.id + TensorProduct.map LinearMap.id deg' :
      Module.End K ((J →₀ K) ⊗[K] F')))
    (P' := ⊤) (Λ := TensorProduct.map ((innerRep ρ).signOp r) L) r t c
    (fun x z _ => map_signOp_lineOp (innerRep ρ) r (fun x hx => by rw [strace_eq_zero_of_odd hx, mul_zero]) hL x z)
    (fun z _ => map_signOp_modeEnergy (innerRep ρ) r _ c hdeg z) (fun _ _ => Submodule.mem_top)
    (fun z hz => map_signOp_eq_zero (innerRep ρ) r hinj hz)
  exact ⟨w, f, hf, hf0, h1, h2⟩

end Explicit

end W1Infinity.BRST.Hook
