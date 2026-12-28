module

public import W1Infinity.BRST.LineOperators.Count.EquivariantMaps

/-!
# Changes of the modes of the letters

Let `F` be the algebra of the polynomials in supercommuting letters `a₍ₘ₎`, `m < 0`. This file contains the linear maps
that replace every letter by another one.

* `letterShift ψ φ`: **the linear map that replaces the letter `a₍ₘ₎` by the letter `ψ(a)₍φ(a,m)₎`**. The new letters
  may belong to a different set. If `φ(a, m) ≥ 0`, then the letter is replaced by zero, because the operators with
  nonnegative modes are zero on polynomials.
* `exists_leftInverse_letterShift`: if different letters of a set `P` are replaced by different letters, then the map is
  injective on the polynomials in the letters of `P`. More precisely, there is a linear map in the opposite direction
  that is a left inverse on these polynomials.
* `letterShift_degOp`: if the degrees of the letters agree, then the map commutes with the operators of the degree. For
  polynomials every function on the letters defines such an operator (`commOPE_isDegree`).
* `lineShift ψ φt φx φy`: the map `letterShift` for the letters `t_s`, `x_a`, `y_a`, where the change of the mode is the
  same for all `x_a` and for all `y_a`. **This map commutes with the action of `𝔤𝔩(M|L)`** (`lineShift_lineDer`).
* `lineShift_mem_weightMaps`, `eq_zero_of_lineShift`: let the weights of the letters be preserved (`modeEnergy`), and
  let different letters be replaced by different letters. Then the map `lineShift` defines an injective linear map from
  the equivariant maps with given letters and with a given weight to such maps with the new letters.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

/-! ### Polynomials in general letters -/

section General

variable {K G G' : Type*} [Field K] [Algebra ℚ K] {par : G → Parity} {par' : G' → Parity}

/-- The operators with nonnegative modes are zero on the polynomials. -/
theorem op_nonneg_eq_zero (a : G) {m : ℤ} (hm : 0 ≤ m) (v : SymbolAlgebra K par) :
    Voa.op (commOPE K par) a m v = 0 := by
  rw [← Voa.prod_gen]
  exact prod_nonneg_eq_zero _ _ hm

variable (ψ : G → G') (φ : G → ℤ → ℤ) (hψ : ∀ a, par' (ψ a) = par a)

variable (K) in
include hψ in
/-- The replacement of the letters exists as a linear map, because the new letters supercommute with the same signs. -/
theorem exists_letterShift : ∃ Λ : SymbolAlgebra K par →ₗ[K] SymbolAlgebra K par',
    Λ (Voa.vac _) = Voa.vac _ ∧ ∀ a m v, m < 0 → Λ (Voa.op _ a m v) = Voa.op _ (ψ a) (φ a m) (Λ v) :=
  exists_freeLift (fun a m => Voa.op _ (ψ a) (φ a m)) (fun a b l m _ _ v => by
    rw [← hψ, ← hψ]; exact comm_op_op _ _ _ _ v) _

variable (K) in
/-- **The replacement of the letters**: the linear map that replaces the letter `a₍ₘ₎` by `ψ(a)₍φ(a,m)₎`. Here `ψ`
preserves the parity. Letters with `φ(a, m) ≥ 0` are replaced by zero. -/
def letterShift : SymbolAlgebra K par →ₗ[K] SymbolAlgebra K par' := (exists_letterShift K ψ φ hψ).choose

/-- The polynomial `1` is mapped to `1`. -/
theorem letterShift_vac : letterShift K ψ φ hψ (Voa.vac _) = Voa.vac _ :=
  (exists_letterShift K ψ φ hψ).choose_spec.1

/-- The value on the product with a letter. -/
theorem letterShift_op (a : G) {m : ℤ} (hm : m < 0) (v : SymbolAlgebra K par) :
    letterShift K ψ φ hψ (Voa.op _ a m v) = Voa.op _ (ψ a) (φ a m) (letterShift K ψ φ hψ v) :=
  (exists_letterShift K ψ φ hψ).choose_spec.2 a m v hm

/-- **The letters that occur after the replacement.** If the letters of `P` are replaced by letters of `Q` or by zero,
then the polynomials in the letters of `P` are mapped to polynomials in the letters of `Q`. -/
theorem letterShift_mem {P : Set (G × ℤ)} {Q : Set (G' × ℤ)} (hP : ∀ x ∈ P, x.2 < 0)
    (hPQ : ∀ x ∈ P, φ x.1 x.2 < 0 → (ψ x.1, φ x.1 x.2) ∈ Q) {v : SymbolAlgebra K par}
    (hv : v ∈ letterSpan (commOPE K par) P) : letterShift K ψ φ hψ v ∈ letterSpan (commOPE K par') Q := by
  refine (Submodule.span_le (p := (letterSpan (commOPE K par') Q).comap (letterShift K ψ φ hψ))).mpr ?_ hv
  rintro _ ⟨l, hl, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  induction l with
  | nil => rw [Voa.word_nil, letterShift_vac]; exact vac_mem_letterSpan
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp hl
    rw [Voa.word_cons, letterShift_op _ _ _ _ (hP x h1)]
    by_cases h3 : φ x.1 x.2 < 0
    · exact op_mem_letterSpan (hPQ x h1 h3) (ih h2)
    · rw [op_nonneg_eq_zero _ (not_lt.mp h3)]
      exact zero_mem _

/-- **A left inverse.** If different letters of the set `P` are replaced by different letters with negative modes, then
there is a linear map that is a left inverse of the replacement on the polynomials in the letters of `P`. -/
theorem exists_leftInverse_letterShift {P : Set (G × ℤ)} (hP : ∀ x ∈ P, x.2 < 0) (hφ : ∀ x ∈ P, φ x.1 x.2 < 0)
    (hi : Set.InjOn (fun x : G × ℤ => (ψ x.1, φ x.1 x.2)) P) :
    ∃ Λ : SymbolAlgebra K par' →ₗ[K] SymbolAlgebra K par, ∀ v ∈ letterSpan (commOPE K par) P,
      Λ (letterShift K ψ φ hψ v) = v := by
  classical
  -- the letter of `P` that is replaced by a given letter
  let t : G' → ℤ → Module.End K (SymbolAlgebra K par) := fun b k =>
    if h : ∃ x ∈ P, (ψ x.1, φ x.1 x.2) = (b, k) then Voa.op _ h.choose.1 h.choose.2 else 0
  have ht : ∀ x ∈ P, t (ψ x.1) (φ x.1 x.2) = Voa.op _ x.1 x.2 := fun x hx => by
    have h : ∃ y ∈ P, (ψ y.1, φ y.1 y.2) = (ψ x.1, φ x.1 x.2) := ⟨x, hx, rfl⟩
    have h1 : h.choose = x := hi h.choose_spec.1 hx h.choose_spec.2
    change (if h : _ then _ else _) = _
    rw [dite_eq_left h, h1]
  obtain ⟨Λ, h1, h2⟩ := exists_freeLift (par := par') t (fun a b l m _ _ v => by
    by_cases h : ∃ x ∈ P, (ψ x.1, φ x.1 x.2) = (a, l)
    · obtain ⟨x, hx, hx'⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hx'
      by_cases h' : ∃ y ∈ P, (ψ y.1, φ y.1 y.2) = (b, m)
      · obtain ⟨y, hy, hy'⟩ := h'
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hy'
        dsimp only
        rw [ht x hx, ht y hy, hψ, hψ]
        exact comm_op_op _ _ _ _ v
      · have h3 : t b m = 0 := dite_eq_right h'
        rw [h3, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero]
    · have h3 : t a l = 0 := dite_eq_right h
      rw [h3, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, smul_zero]) (Voa.vac _)
  refine ⟨Λ, fun v hv => ?_⟩
  refine (Submodule.span_le (p := LinearMap.eqLocus (Λ ∘ₗ letterShift K ψ φ hψ) LinearMap.id)).mpr ?_ hv
  rintro _ ⟨l, hl, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_eqLocus]
  induction l with
  | nil => rw [Voa.word_nil, LinearMap.comp_apply, letterShift_vac, h1]; rfl
  | cons x l ih =>
    obtain ⟨h3, h4⟩ := List.forall_mem_cons.mp hl
    have ih' : Λ (letterShift K ψ φ hψ (Voa.word _ l)) = Voa.word _ l := ih h4
    rw [Voa.word_cons, LinearMap.comp_apply, letterShift_op _ _ _ _ (hP x h3), h2 _ _ _ (hφ x h3), ih', ht x h3]
    rfl

/-- **The degrees after the replacement.** If the new letters have the same degrees, then the replacement commutes with
the operators that multiply a word by its degree. -/
theorem letterShift_degOp {δ : G → ℤ → ℤ} {δ' : G' → ℤ → ℤ}
    (h : ∀ a m, m < 0 → φ a m < 0 → δ' (ψ a) (φ a m) = δ a m) (v : SymbolAlgebra K par) :
    letterShift K ψ φ hψ (degOp (commOPE_isDegree δ) v) =
      degOp (commOPE_isDegree δ') (letterShift K ψ φ hψ v) := by
  refine Voa.linearMap_ext (f := letterShift K ψ φ hψ ∘ₗ degOp (commOPE_isDegree δ))
    (g := degOp (commOPE_isDegree δ') ∘ₗ letterShift K ψ φ hψ) ?_ (fun a m v hm hv => ?_) v
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, degOp_vac, map_zero, letterShift_vac, degOp_vac]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply] at hv ⊢
    rw [degOp_op, map_add, map_smul, letterShift_op _ _ _ _ hm, letterShift_op _ _ _ _ hm, hv, degOp_op]
    by_cases h1 : φ a m < 0
    · rw [h a m hm h1]
    · rw [op_nonneg_eq_zero _ (not_lt.mp h1), smul_zero, smul_zero]

end General

/-! ### Changes of the modes for the line spaces -/

section Line

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} {n n' : ℕ} {p : I → Parity} {J J' : Type*}
  (ψ : Fin n → Fin n') (φt : Fin n → ℤ → ℤ) (φx φy : ℤ → ℤ)

/-- The change of the modes for the letters `t_s`, `x_a`, `y_a`. It is the same function for all letters `x_a`, and for
all letters `y_a`. -/
def lineMode : Fin n ⊕ (I ⊕ I) → ℤ → ℤ := Sum.elim φt (Sum.elim (fun _ => φx) fun _ => φy)

/-- The letter `t_s` is replaced by `t_{ψ(s)}`, and the letters `x_a`, `y_a` keep their names. -/
def lineLetter : Fin n ⊕ (I ⊕ I) → Fin n' ⊕ (I ⊕ I) := Sum.map ψ id

variable (p) in
/-- The names of the letters change such that the parities are preserved. -/
theorem linePar_lineLetter (a : Fin n ⊕ (I ⊕ I)) : linePar n' p (lineLetter ψ a) = linePar n p a := by
  rcases a with s | a <;> rfl

variable (K p) in
/-- **The change of the modes for the line spaces**: the linear map between the algebras of the letters that replaces
`t_s₍ₘ₎` by `t_{ψ(s)}₍φt(s,m)₎`, `x_a₍ₘ₎` by `x_a₍φx(m)₎`, and `y_a₍ₘ₎` by `y_a₍φy(m)₎`. Letters with a nonnegative new
mode are replaced by zero. -/
def lineShift : LineFree K n p →ₗ[K] LineFree K n' p :=
  letterShift K (lineLetter ψ) (lineMode φt φx φy) (linePar_lineLetter p ψ)

/-- **The change of the modes commutes with the action of `𝔤𝔩(M|L)`.** -/
theorem lineShift_lineDer [DecidableEq I] (x : I × I) (f : LineFree K n p) :
    lineShift K p ψ φt φx φy (lineDer K n p x f) = lineDer K n' p x (lineShift K p ψ φt φx φy f) := by
  refine Voa.linearMap_ext (f := lineShift K p ψ φt φx φy ∘ₗ lineDer K n p x)
    (g := lineDer K n' p x ∘ₗ lineShift K p ψ φt φx φy) ?_ (fun a m v hm hv => ?_) f
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, lineDer_vac, map_zero, lineShift, letterShift_vac, lineDer_vac]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply] at hv ⊢
    have h1 : ∀ b v, lineShift K p ψ φt φx φy (Voa.op _ b m v) =
        Voa.op _ (lineLetter ψ b) (lineMode φt φx φy b m) (lineShift K p ψ φt φx φy v) := fun b v =>
      letterShift_op _ _ _ b hm v
    rw [lineDer_op, map_add, map_smul, h1, h1, hv, lineDer_op, linePar_lineLetter,
      LinearMap.map_finsupp_linearCombination]
    refine congrArg₂ (· + ·) rfl ?_
    -- the images of the letters under the matrix unit
    rcases a with s | a | a
    · exact (map_zero _).trans (map_zero _).symm
    · change Finsupp.linearCombination K _ (if x.1 = a then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)) =
        Finsupp.linearCombination K _ (if x.1 = a then _ else (0 : (Fin n' ⊕ (I ⊕ I)) →₀ K))
      split_ifs
      · rw [map_smul, map_smul, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
        exact congrArg (fun z => _ • (1 : K) • z) (h1 _ v)
      · rw [map_zero, map_zero]
    · change Finsupp.linearCombination K _ (if x.2 = a then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)) =
        Finsupp.linearCombination K _ (if x.2 = a then _ else (0 : (Fin n' ⊕ (I ⊕ I)) →₀ K))
      split_ifs
      · rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]
        exact congrArg (fun z => (1 : K) • z) (h1 _ v)
      · rw [map_zero, map_zero]

variable {ψ φt φx φy} {δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ} {δ' : Fin n' ⊕ (I ⊕ I) → ℤ → ℤ}
  {P : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)} {Q : Set ((Fin n' ⊕ (I ⊕ I)) × ℤ)}

variable (ψ φt φx φy) in
/-- The change of the modes in the second factor of `τ ⊗ F` commutes with the action of `𝔤𝔩(M|L)`. -/
theorem map_lineShift_lineOp [DecidableEq I] (τ : GlRep K p J) (x : I × I) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    TensorProduct.map LinearMap.id (lineShift K p ψ φt φx φy) (lineOp n τ x z) =
      lineOp n' τ x (TensorProduct.map LinearMap.id (lineShift K p ψ φt φx φy) z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u f =>
    rw [lineOp_tmul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, lineOp_tmul,
      lineShift_lineDer]
    rfl

/-- The change of the modes in the second factor of `τ ⊗ F` is compatible with the operators of the weights, if the new
letters have the same weights. -/
theorem map_lineShift_modeEnergy (hδ : ∀ a m, m < 0 → lineMode φt φx φy a m < 0 →
      δ' (lineLetter ψ a) (lineMode φt φx φy a m) = δ a m) (k : J → ℤ) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    TensorProduct.map LinearMap.id (lineShift K p ψ φt φx φy) (modeEnergy n p δ k z) =
      modeEnergy n' p δ' k (TensorProduct.map LinearMap.id (lineShift K p ψ φt φx φy) z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u f =>
    rw [modeEnergy_tmul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      modeEnergy_tmul]
    exact congrArg₂ (· + ·) rfl (congrArg (u ⊗ₜ[K] ·) (letterShift_degOp _ _ _ hδ f))

/-- The change of the modes in the second factor of `τ ⊗ F` maps the polynomials in the letters of `P` to polynomials in
the letters of `Q`, if the new letters belong to `Q`. -/
theorem map_lineShift_mem (hP : ∀ x ∈ P, x.2 < 0)
    (hPQ : ∀ x ∈ P, lineMode φt φx φy x.1 x.2 < 0 → (lineLetter ψ x.1, lineMode φt φx φy x.1 x.2) ∈ Q)
    {z : (J →₀ K) ⊗[K] LineFree K n p} (hz : z ∈ tensorIn _ (letterSpan _ P)) :
    TensorProduct.map LinearMap.id (lineShift K p ψ φt φx φy) z ∈ tensorIn _ (letterSpan _ Q) :=
  map_mem_tensorIn _ (fun _ hf => letterShift_mem _ _ _ hP hPQ hf) hz

/-- **The change of the modes for equivariant maps.** Let the change of the modes preserve the weights of the letters,
and let it map the letters in `P` to letters in `Q`. Then the composition with it maps the equivariant maps of the
weight `w` with letters in `P` to those with letters in `Q`. -/
theorem lineShift_mem_weightMaps [DecidableEq I] {τ : GlRep K p J} {σ : GlRep K p J'} {k : J → ℤ} {w : ℤ}
    (hP : ∀ x ∈ P, x.2 < 0) (hδ : ∀ a m, m < 0 → lineMode φt φx φy a m < 0 →
      δ' (lineLetter ψ a) (lineMode φt φx φy a m) = δ a m)
    (hPQ : ∀ x ∈ P, lineMode φt φx φy x.1 x.2 < 0 → (lineLetter ψ x.1, lineMode φt φx φy x.1 x.2) ∈ Q)
    {f : (J' →₀ K) →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p}
    (hf : f ∈ weightMaps (lineOp n τ) (modeEnergy n p δ k) (tensorIn _ (letterSpan _ P)) σ w) :
    TensorProduct.map LinearMap.id (lineShift K p ψ φt φx φy) ∘ₗ f ∈
      weightMaps (lineOp n' τ) (modeEnergy n' p δ' k) (tensorIn _ (letterSpan _ Q)) σ w := by
  have h := comp_mem_weightMaps (c := 0) (O' := lineOp n' τ) (E' := modeEnergy n' p δ' k)
    (P' := tensorIn _ (letterSpan _ Q)) (fun x t _ => map_lineShift_lineOp ψ φt φx φy τ x t) (fun t _ => by
      rw [Int.cast_zero, zero_smul, add_zero]
      exact map_lineShift_modeEnergy hδ k t) (fun t ht => map_lineShift_mem hP hPQ ht) hf
  rwa [sub_zero] at h

/-- **The change of the modes is injective** on the maps with values in `τ ⊗ F'`, where `F'` consists of the polynomials
in the letters of `P`, if different letters of `P` are replaced by different letters. -/
theorem eq_zero_of_lineShift (hP : ∀ x ∈ P, x.2 < 0) (hφ : ∀ x ∈ P, lineMode φt φx φy x.1 x.2 < 0)
    (hi : Set.InjOn (fun x : (Fin n ⊕ (I ⊕ I)) × ℤ => (lineLetter ψ x.1, lineMode φt φx φy x.1 x.2)) P)
    {f : (J' →₀ K) →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p} (hf : ∀ u, f u ∈ tensorIn _ (letterSpan _ P))
    (h0 : TensorProduct.map LinearMap.id (lineShift K p ψ φt φx φy) ∘ₗ f = 0) : f = 0 := by
  obtain ⟨Λ, hΛ⟩ := exists_leftInverse_letterShift (K := K) (par := linePar n p) (par' := linePar n' p) _ _
    (linePar_lineLetter p ψ) hP hφ hi
  refine LinearMap.ext fun u => ?_
  have h1 : ∀ z ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) P),
      TensorProduct.map LinearMap.id Λ (TensorProduct.map LinearMap.id (lineShift K p ψ φt φx φy) z) = z := by
    intro z hz
    refine tensorIn_le (S := LinearMap.eqLocus (TensorProduct.map LinearMap.id Λ ∘ₗ
      TensorProduct.map LinearMap.id (lineShift K p ψ φt φx φy)) LinearMap.id) (fun u f hf => ?_) hz
    rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.map_tmul]
    exact congrArg (u ⊗ₜ[K] ·) (hΛ f hf)
  have h2 : TensorProduct.map LinearMap.id (lineShift K p ψ φt φx φy) (f u) = 0 := LinearMap.congr_fun h0 u
  rw [← h1 _ (hf u), h2, map_zero]
  rfl

end Line

end W1Infinity.BRST
