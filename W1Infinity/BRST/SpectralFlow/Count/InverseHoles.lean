module

public import W1Infinity.BRST.SpectralFlow.Count.HoleSteps
public import W1Infinity.BRST.Representations.GlPairing

/-!
# Steps for inverted letters of one mode: the bosonic hole step

Let `V` be the defining representation of `𝔤𝔩(M|L)`, with the basis `y_a`, `a ∈ I`. For `N > M > 0` and a third label
`ν` with `N - M` columns the modules with the twist (`twistFlowModule`) are obtained from the Drinfeld–Sokolov reduction
by inverting the even letters `y_a` of some modes, in steps `X ↦ X[y_a⁻¹]/X`, one for every letter. On the polynomials
in the letters of one mode the result is the top local cohomology `H` of the polynomial algebra `Sym(V)` along its even
variables: the classes of the *inverse monomials* `∏_{a even} y_a^{-e_a - 1} ∏_{a odd} y_a^{1 - e_a}`, `e_a ≥ 0`,
`e_a ≤ 1` for odd `a`, on which `E_ab` acts by the derivation `y_a ∂/∂y_b`. A monomial with a non-negative power of an
even variable is zero in `H`. *Local duality* says that the residue pairing of `H` with `Sym(V)` identifies the classes
of the dual degree `b = ∑ e_a` with the dual of `Sym^b(V)`, twisted by `Ber(V)^{-1}`, the character `-str` (`holeRep`):

    H ≅ ⊕_b Sym^b(V)^* ⊗ Ber(V)^{-1}.

The field has characteristic zero. So `Sym^b(V)` has the covariant type of one row of `b` cells, its dual has the
contravariant type of this row, and the inverted letters of one mode behave like the letters `x_a` of the dual of `V`:
by the Pieri rule they add a horizontal strip with `b` cells to a representation of contravariant type `l`. The factor
`Ber^{-1}` moves the twist of the source by one unit of `str`, as in the step for odd letters (`dimLE_holeStep`), which
is the case `M = 0` of the same duality (`Λ^b(V) ≅ Λ^{L-b}(V)^* ⊗ Ber^{-1}`, `isContravariant_sym_addStr`).

* `holeRep K p b`: the representation `Sym^b(V)^* ⊗ (-str)` with the dual basis of the monomials of degree `b`, the
  classes of the inverse monomials of dual degree `b`.
* `holeRep_act_of_even`: **local duality for even variables.** If all indices are even, then `E_ab` maps the class of
  `y^{-e-1}` to `-(e_b + 1)` times the class of `y^{-e'-1}` with `e' + ε_a = e + ε_b`; this is the action of the
  derivation `y_a ∂/∂y_b` on the inverse monomials, where the exponent `-(e_b + 1)` of `y_b` gives the factor and a zero
  exponent of `y_a` gives zero.
* `isContravariant_holeRep_addStr`: `holeRep K p b ⊗ str` has the contravariant type of one row of `b` cells.
* `exists_isSumContravariant_holeRep`: **the Pieri rule for the inverted letters.** For `X` of contravariant type `l`
  the tensor product `X ⊗ holeRep K p b ⊗ str` is a direct sum of representations of different contravariant types `ν`,
  where `ν/l` is a horizontal strip with `b` cells.
* `dimLE_invHoleStep`, `dimLE_invHoleStep_tensor`: **the step for the inverted letters of one mode.** The equivariant
  maps from `σ ⊗ (t · str)` to `(X ⊗ holeRep K p b) ⊗ F` are bounded by the equivariant maps from `σ ⊗ ((t + 1) · str)`
  to `X_ν ⊗ F`, where `X_ν` has the contravariant type `ν` and `ν/l` is a horizontal strip with `b` cells. If the
  letters of the mode have the weight `-D`, then the classes of the dual degree `b` have the weight
  `c = D b + D (M - L)`, and the weight of the maps decreases by `c`. In the second version a further factor `R` of the
  target is carried along. The separation of the inverted letters of one mode from the other letters, which gives the
  factor `holeRep K p b` of the target, is not part of this file.

*Proof.* `holeRep_act_of_even` is the definition of the dual representation (`dualAct`) and of `sym` (the operator
`e_a ∂/∂e_b`), with the shift by `-str` on the diagonal. `isContravariant_holeRep_addStr` is `IsCovariant.dual` for
`isCovariant_sym`; if the row of `b` cells does not belong to the hook, there are no monomials of degree `b`. The Pieri
rule is `IsContravariant.tensor_row`. For the step, an equivariant map from `σ ⊗ (t · str)` to `τ ⊗ F` is an
equivariant map from `σ ⊗ ((t + 1) · str)` to `(τ ⊗ str) ⊗ F` (`weightMaps_addStr_le`), and the factor `str` is moved
to `holeRep K p b`. Then the Pieri rule decomposes the target (`DimLE.of_sum`). In the second version the tensor
product of a direct sum with `R` is the direct sum of the tensor products with `R`.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

namespace GlRep

/-! ### Tensor products with the supertrace and with direct sums -/

section Tensor

variable {K : Type*} [CommRing K] {I : Type*} [DecidableEq I] {p : I → Parity} {J J' : Type*}

/-- The multiple of the supertrace on a tensor product can be moved to the second factor. -/
private theorem addStr_tensor_right (ρ : GlRep K p J) (σ : GlRep K p J') (t : ℤ) :
    ((ρ.tensor σ).addStr t).IsHom (ρ.tensor (σ.addStr t)) LinearMap.id where
  map_op x v := by
    refine LinearMap.congr_fun (linearMap_ext_pair (f := ((ρ.tensor σ).addStr t).op x)
      (g := (ρ.tensor (σ.addStr t)).op x) fun u v => ?_) v
    rw [addStr_op, tensor_op, tensor_op, addStr_op, pair_add_right, pair_smul_right, strace]
    split_ifs with h
    · -- the diagonal matrix units are even
      rw [h, Parity.add_self, signOp_even, add_assoc]
    · rw [mul_zero, zero_smul, zero_smul, add_zero, add_zero]
  map_sign _ := rfl

/-- The multiple of the supertrace on a tensor product can be moved to the first factor. -/
private theorem addStr_tensor_left (ρ : GlRep K p J) (σ : GlRep K p J') (t : ℤ) :
    ((ρ.tensor σ).addStr t).IsHom ((ρ.addStr t).tensor σ) LinearMap.id :=
  (IsHom.symm (f := LinearEquiv.refl K _) (addStr_tensor (ρ := ρ) (σ := σ) t)).comp (addStr_tensor_right ρ σ t)

/-- The identity map is a homomorphism. -/
private theorem isHom_id (ρ : GlRep K p J) : ρ.IsHom ρ LinearMap.id := ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- The tensor product of two identity maps is the identity map. -/
private theorem mapPair_id : mapPair (LinearMap.id : (J →₀ K) →ₗ[K] (J →₀ K)) (LinearMap.id : (J' →₀ K) →ₗ[K] _) =
    LinearMap.id :=
  linearMap_ext_pair fun u v => by rw [mapPair_pair]; rfl

/-- **The tensor product of a direct sum with a representation `R`** is the direct sum of the tensor products with `R`.
The isomorphism maps the basis vector `((ν, j), r)` to `(ν, (j, r))`. -/
private theorem isHom_sigmaProdDistrib {N : Type*} {L : N → Type*} (Y : ∀ ν, GlRep K p (L ν)) {B : Type*}
    (R : GlRep K p B) : ((sigma Y).tensor R).IsHom (sigma fun ν => (Y ν).tensor R)
      (Finsupp.domLCongr (Equiv.sigmaProdDistrib L B) :
        (((Σ ν, L ν) × B) →₀ K) ≃ₗ[K] ((Σ ν, L ν × B) →₀ K)).toLinearMap := by
  -- the inverse map is given by the inclusions of the summands
  have h : (Finsupp.domLCongr (Equiv.sigmaProdDistrib L B) :
      (((Σ ν, L ν) × B) →₀ K) ≃ₗ[K] ((Σ ν, L ν × B) →₀ K)).symm.toLinearMap =
        sigmaLift fun ν => mapPair (sigmaIncl K L ν) LinearMap.id := by
    refine Finsupp.lhom_ext fun x a => ?_
    obtain ⟨ν, j, r⟩ := x
    rw [LinearEquiv.coe_coe, Finsupp.domLCongr_symm, Finsupp.domLCongr_single,
      ← sigmaIncl_single (J := fun ν => L ν × B), sigmaLift_sigmaIncl,
      show Finsupp.single (j, r) a = pair (Finsupp.single j a) (Finsupp.single r 1) by rw [pair_single, mul_one],
      mapPair_pair, LinearMap.id_apply, sigmaIncl_single, pair_single, mul_one]
    rfl
  have h1 : (sigma fun ν => (Y ν).tensor R).IsHom ((sigma Y).tensor R) (Finsupp.domLCongr
      (Equiv.sigmaProdDistrib L B) : (((Σ ν, L ν) × B) →₀ K) ≃ₗ[K] ((Σ ν, L ν × B) →₀ K)).symm.toLinearMap := by
    rw [h]
    exact isHom_sigmaLift _ fun ν => (isHom_sigmaIncl Y ν).tensor (isHom_id R)
  simpa only [LinearEquiv.symm_symm] using h1.symm

end Tensor

section HoleRep

variable (K : Type*) [Field K] [CharZero K] {I : Type u} [Fintype I] [DecidableEq I] (p : I → Parity) (b : ℕ)

/-- **The classes of the inverse monomials of dual degree `b`**: the dual of the symmetric power `Sym^b(V)` of the
defining representation, with the dual basis of the monomials, twisted by `Ber(V)^{-1}`, the character `-str`. By local
duality this is the part of dual degree `b` of the top local cohomology of `Sym(V)` along its even variables. -/
abbrev holeRep : GlRep K p (SymIndex p b) :=
  letI := Fintype.ofFinite (SymIndex p b)
  (sym K p b).dual.addStr (-1)

variable {K p b}

omit [CharZero K] [Fintype I] in
/-- The shifts by multiples of the supertrace add up: `(ρ ⊗ (s · str)) ⊗ (t · str) = ρ ⊗ ((s + t) · str)`. -/
private theorem addStr_addStr {J : Type*} (ρ : GlRep K p J) (s t : ℤ) :
    (ρ.addStr s).addStr t = ρ.addStr (s + t) := by
  refine GlRep.ext rfl (funext fun x => funext fun j => ?_) (funext fun j => funext fun i => ?_)
  · change (ρ.act x j + _) + _ = ρ.act x j + _
    rw [add_assoc]
    congr 1
    split_ifs
    · rw [← Finsupp.single_add]
      congr 1
      push_cast
      ring
    · rw [add_zero]
  · change (ρ.wt j i + s * _) + t * _ = ρ.wt j i + (s + t) * _
    ring

omit [CharZero K] [DecidableEq I] in
/-- There are no monomials of degree `b`, if the diagram with one row of `b` cells does not belong to the hook: then
all variables are odd, and there are fewer than `b` of them. -/
private theorem isEmpty_symIndex (h : ¬InHook p (rowDiagram b)) : IsEmpty (SymIndex p b) := by
  classical
  rw [InHook, not_not, mem_rowDiagram] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun m => ?_⟩
  have h3 : ∀ i, p i = .odd := fun i => by
    cases h4 : p i
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h4⟩) (Finset.card_eq_zero.mp h1 ▸ Finset.notMem_empty i)
    · rfl
  have h4 : oddCount p = Fintype.card I :=
    congrArg Finset.card (Finset.filter_true_of_mem fun i _ => h3 i)
  have h5 : ∑ i, m.1 i ≤ ∑ _i : I, 1 := Finset.sum_le_sum fun i _ => m.2.1 i (h3 i)
  rw [m.2.2, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, ← h4] at h5
  omega

omit [Fintype I] in
/-- Replacing one factor `e_c` of a monomial by `e_a` gives `e^{m'}` if and only if `e^m e_a = e^{m'} e_c`. -/
private theorem sub_add_single_eq_iff {m m' : I → ℕ} {a c : I} (h : m c ≠ 0) :
    m - Pi.single c 1 + Pi.single a 1 = m' ↔ m + Pi.single a 1 = m' + Pi.single c 1 := by
  simp only [funext_iff, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  refine forall_congr' fun i => ?_
  split_ifs with h1 h2 <;> subst_vars <;> omega

/-- **Local duality for even variables.** If all indices are even, the matrix unit `E_ab` maps the class of the inverse
monomial `y^{-e-1}` to `-(e_b + 1)` times the class of `y^{-e'-1}`, where `e' + ε_a = e + ε_b`, and to zero if there is
no such `e'`. This is the action of the derivation `y_a ∂/∂y_b` on the inverse monomials, in which a monomial with a
vanishing exponent of an even variable is zero. -/
theorem holeRep_act_of_even (hp : ∀ a, p a = .even) (x : I × I) (e e' : SymIndex p b) :
    (holeRep K p b).act x e e' =
      if e'.1 + Pi.single x.1 1 = e.1 + Pi.single x.2 1 then -((e.1 x.2 : K) + 1) else 0 := by
  let := Fintype.ofFinite (SymIndex p b)
  obtain ⟨a, c⟩ := x
  -- all signs are one
  have hm : ∀ d m, moveSign K p d m = 1 := fun d m => Finset.prod_eq_one fun i _ => by
    split_ifs
    · rw [hp d, Parity.koszulSign_even_left, one_pow]
    · rfl
  -- the dual of `e_a ∂/∂e_c`, shifted by `-str`
  have h1 : (holeRep K p b).act (a, c) e e' =
      -(if e'.1 - Pi.single c 1 + Pi.single a 1 = e.1 then (e'.1 c : K) else 0) -
        (if a = c then 1 else 0) * (if e = e' then 1 else 0) := by
    rw [addStr_act, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, strace]
    change -Parity.koszulSign K (p a + p c) ((sym K p b).par e) *
      symOp K p (a, c) (Finsupp.single e'.1 1) e.1 + _ = _
    rw [hp a, hp c, Parity.add_self, Parity.koszulSign_even_left, symOp_single, hm, hm, hp a, hp c,
      Finsupp.single_apply]
    simp only [upCoeff, downCoeff, one_mul, mul_one, smul_eq_mul]
    split_ifs <;> simp_all [sgn_even, sub_eq_add_neg]
  rw [h1]
  dsimp only
  by_cases hQ : e'.1 + Pi.single a 1 = e.1 + Pi.single c 1
  · rw [ite_eq_left hQ]
    have hc := congrFun hQ c
    simp only [Pi.add_apply, Pi.single_apply, ite_true] at hc
    by_cases hac : a = c
    · -- the diagonal matrix unit: `e = e'`
      subst hac
      obtain rfl : e = e' := Subtype.ext (add_right_cancel hQ).symm
      rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
      by_cases h0 : e.1 a = 0
      · rw [h0]
        simp
      · rw [ite_eq_left (sub_add_single h0)]
        ring
    · -- the exponent of `e_c` in `e'` is one more than in `e`
      rw [ite_eq_right hac, zero_mul, sub_zero, ite_eq_right (Ne.symm hac)] at *
      have h0 : e'.1 c = e.1 c + 1 := by omega
      rw [ite_eq_left ((sub_add_single_eq_iff (by omega)).mpr hQ), h0]
      push_cast
      ring
  · rw [ite_eq_right hQ]
    have h2 : (if a = c then (1 : K) else 0) * (if e = e' then 1 else 0) = 0 := by
      by_cases hac : a = c
      · refine (congrArg _ (ite_eq_right fun hee => hQ ?_)).trans (mul_zero _)
        rw [hac, hee]
      · rw [ite_eq_right hac, zero_mul]
    rw [h2, sub_zero, neg_eq_zero]
    by_cases h0 : e'.1 c = 0
    · simp [h0]
    · exact ite_eq_right fun hP => hQ ((sub_add_single_eq_iff h0).mp hP)

/-- **The inverted letters of one mode have the contravariant type of one row.** The representation
`holeRep K p b ⊗ str = Sym^b(V)^*` has the contravariant type of the Young diagram with one row of `b` cells, if this
diagram belongs to the hook. -/
theorem isContravariant_holeRep_addStr (h : InHook p (rowDiagram b)) :
    ((holeRep K p b).addStr 1).IsContravariant (rowDiagram b) := by
  let := Fintype.ofFinite (SymIndex p b)
  rw [holeRep, addStr_addStr, neg_add_cancel, addStr_zero]
  exact (isCovariant_sym h).dual

/-- **The Pieri rule for the inverted letters.** Let `X` be a representation of contravariant type `l`. Then
`X ⊗ (holeRep K p b ⊗ str)` is a direct sum of representations of contravariant types `ν`, without repetition, where
every `ν` arises from `l` by adding a horizontal strip with `b` cells. -/
theorem exists_isSumContravariant_holeRep {J : Type*} {X : GlRep K p J} {l : YoungDiagram}
    (hX : X.IsContravariant l) (b : ℕ) :
    ∃ T : Finset YoungDiagram, (∀ ν ∈ T, IsHorizontalStrip l ν ∧ ν.card = l.card + b) ∧
      (X.tensor ((holeRep K p b).addStr 1)).IsSumContravariant fun ν : T => (ν : YoungDiagram) := by
  by_cases h : InHook p (rowDiagram b)
  · exact hX.tensor_row (isContravariant_holeRep_addStr h)
  · -- there are no monomials of degree `b`, and both sides are zero
    have := isEmpty_symIndex h
    refine ⟨∅, fun ν hν => absurd hν (Finset.notMem_empty ν), fun _ => 0,
      fun ν => absurd ν.2 (Finset.notMem_empty _), fun ν => absurd ν.2 (Finset.notMem_empty _), ?_⟩
    have : IsEmpty (Σ _ : {ν : YoungDiagram // ν ∈ (∅ : Finset YoungDiagram)}, Fin 0) := ⟨fun x => x.2.elim0⟩
    exact ⟨LinearEquiv.ofSubsingleton _ _, fun x v => Subsingleton.elim _ _, fun v => Subsingleton.elim _ _⟩

end HoleRep

end GlRep

/-! ### The step for the inverted letters of one mode -/

section Step

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K] {I : Type u} [Fintype I] [DecidableEq I] {n : ℕ}
  {p : I → Parity} {J J' : Type*} {X : GlRep K p J} {l : YoungDiagram} (hX : X.IsContravariant l) (b : ℕ)
  {δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ} {P : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)} {σ : GlRep K p J'} {t c w : ℤ} {A : Type*}
  {A' : YoungDiagram → Type*}
include hX

/-- **The step for the inverted letters of one mode.** Let `X` be a representation of contravariant type `l`, and let
all basis vectors of `X ⊗ holeRep K p b` have the weight `c`. The equivariant maps of the weight `w` from
`σ ⊗ (t · str)` to `(X ⊗ holeRep K p b) ⊗ F` with letters in `P` are bounded by those of the weight `w - c` from
`σ ⊗ ((t + 1) · str)` to `X_ν ⊗ F`, where `X_ν` are representations of the contravariant types `ν`, for the Young
diagrams `ν` such that `ν/l` is a horizontal strip with `b` cells. If the inverted letters have the weight `-D`, then
`c = D b + D (M - L)`. -/
theorem dimLE_invHoleStep
    (h : ∀ ν, IsHorizontalStrip l ν → ν.card = l.card + b → ∀ (d : ℕ) (X' : GlRep K p (Fin d)),
      X'.IsContravariant ν → DimLE (weightMaps (lineOp n X') (modeEnergy n p δ fun _ => 0)
        (tensorIn _ (letterSpan _ P)) (σ.addStr (t + 1)) (w - c)) (A' ν))
    (he : ∃ e : (Σ ν : {ν // IsHorizontalStrip l ν ∧ ν.card = l.card + b}, A' ν) → A, Function.Injective e) :
    DimLE (weightMaps (lineOp n (X.tensor (GlRep.holeRep K p b))) (modeEnergy n p δ fun _ => c)
      (tensorIn _ (letterSpan _ P)) (σ.addStr t) w) A := by
  -- one unit of `str` moves from the source to the target
  refine .mono ?_ (weightMaps_addStr_le (X.tensor (GlRep.holeRep K p b)) σ 1 t _ _ w)
  -- the Pieri rule for `X ⊗ Sym^b(V)^*`
  obtain ⟨T, hT, d, X', hX', g, hg⟩ := GlRep.exists_isSumContravariant_holeRep (K := K) hX b
  obtain ⟨e, he⟩ := he
  refine .of_sum (X := X') g (hg.comp (GlRep.addStr_tensor_right X _ 1)) (k' := fun _ _ => 0) (c := fun _ => c)
    (fun u s => ?_) (fun ν => h ν (hT ν ν.2).1 (hT ν ν.2).2 _ (X' ν) (hX' ν))
    ⟨fun x => e ⟨⟨x.1.1, hT x.1.1 x.1.2⟩, x.2⟩, he.comp ?_⟩
  · have h1 : wtOp K (fun _ : J × SymIndex p b => c) u = (c : K) • u := by
      ext x
      rw [wtOp_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul, zero_add]
  · rintro ⟨⟨ν, hν⟩, x⟩ ⟨⟨ν', hν'⟩, x'⟩ h1
    obtain ⟨h2, h3⟩ := Sigma.mk.inj_iff.mp h1
    obtain rfl : ν = ν' := congrArg Subtype.val h2
    obtain rfl := eq_of_heq h3
    rfl

/-- **The step for the inverted letters of one mode, with a further factor.** As `dimLE_invHoleStep`, where the target
contains a further representation `R` whose basis vectors have the weights `κ`: the equivariant maps of the weight `w`
from `σ ⊗ (t · str)` to `((X ⊗ holeRep K p b) ⊗ R) ⊗ F` are bounded by those of the weight `w - c` from
`σ ⊗ ((t + 1) · str)` to `(X_ν ⊗ R) ⊗ F`. This is the form in which the inverted letters of several modes are removed
one mode after the other. -/
theorem dimLE_invHoleStep_tensor {B : Type*} (R : GlRep K p B) (κ : B → ℤ)
    (h : ∀ ν, IsHorizontalStrip l ν → ν.card = l.card + b → ∀ (d : ℕ) (X' : GlRep K p (Fin d)),
      X'.IsContravariant ν → DimLE (weightMaps (lineOp n (X'.tensor R)) (modeEnergy n p δ fun x => κ x.2)
        (tensorIn _ (letterSpan _ P)) (σ.addStr (t + 1)) (w - c)) (A' ν))
    (he : ∃ e : (Σ ν : {ν // IsHorizontalStrip l ν ∧ ν.card = l.card + b}, A' ν) → A, Function.Injective e) :
    DimLE (weightMaps (lineOp n ((X.tensor (GlRep.holeRep K p b)).tensor R)) (modeEnergy n p δ fun x => c + κ x.2)
      (tensorIn _ (letterSpan _ P)) (σ.addStr t) w) A := by
  -- one unit of `str` moves from the source to the factor `holeRep` of the target
  refine .mono ?_ (weightMaps_addStr_le ((X.tensor (GlRep.holeRep K p b)).tensor R) σ 1 t _ _ w)
  have hid : (((X.tensor (GlRep.holeRep K p b)).tensor R).addStr 1).IsHom
      ((X.tensor ((GlRep.holeRep K p b).addStr 1)).tensor R) LinearMap.id := by
    have h1 := ((GlRep.addStr_tensor_right X (GlRep.holeRep K p b) 1).tensor (GlRep.isHom_id R)).comp
      (GlRep.addStr_tensor_left (X.tensor (GlRep.holeRep K p b)) R 1)
    rwa [GlRep.mapPair_id, LinearMap.id_comp] at h1
  refine .of_target (LinearEquiv.refl K _) hid (fun u => rfl) ?_
  -- the Pieri rule for `X ⊗ Sym^b(V)^*`, and the direct sum of the tensor products with `R`
  obtain ⟨T, hT, d, X', hX', g, hg⟩ := GlRep.exists_isSumContravariant_holeRep (K := K) hX b
  obtain ⟨e, he⟩ := he
  have hE1 : ∀ v, mapPair g.symm.toLinearMap LinearMap.id
      (mapPair g.toLinearMap (LinearMap.id : (B →₀ K) →ₗ[K] (B →₀ K)) v) = v :=
    LinearMap.congr_fun (linearMap_ext_pair (f := mapPair g.symm.toLinearMap LinearMap.id ∘ₗ
      mapPair g.toLinearMap LinearMap.id) (g := LinearMap.id) fun u v => by simp [mapPair_pair])
  have hE2 : ∀ v, mapPair g.toLinearMap LinearMap.id
      (mapPair g.symm.toLinearMap (LinearMap.id : (B →₀ K) →ₗ[K] (B →₀ K)) v) = v :=
    LinearMap.congr_fun (linearMap_ext_pair (f := mapPair g.toLinearMap LinearMap.id ∘ₗ
      mapPair g.symm.toLinearMap LinearMap.id) (g := LinearMap.id) fun u v => by simp [mapPair_pair])
  let D : (((Σ ν : T, Fin (d ν)) × B) →₀ K) ≃ₗ[K] ((Σ ν : T, Fin (d ν) × B) →₀ K) :=
    Finsupp.domLCongr (Equiv.sigmaProdDistrib (fun ν : T => Fin (d ν)) B)
  let g' : ((J × SymIndex p b) × B →₀ K) ≃ₗ[K] ((Σ ν : T, Fin (d ν) × B) →₀ K) :=
    LinearEquiv.ofLinearMap (D.toLinearMap ∘ₗ mapPair g.toLinearMap LinearMap.id)
      (mapPair g.symm.toLinearMap LinearMap.id ∘ₗ D.symm.toLinearMap)
      (LinearMap.ext fun v => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hE2, LinearEquiv.coe_coe,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.id_apply])
      (LinearMap.ext fun v => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hE1, LinearMap.id_apply])
  -- the coordinates of `g'` on the basis vectors
  have hg1 : ∀ (j : J × SymIndex p b) (r : B) (a : K) (s : Σ ν : T, Fin (d ν) × B),
      g' (Finsupp.single (j, r) a) s = g (Finsupp.single j a) ⟨s.1, s.2.1⟩ * (Finsupp.single r 1 : B →₀ K) s.2.2 := by
    intro j r a s
    change D (mapPair g.toLinearMap LinearMap.id (Finsupp.single (j, r) a)) s = _
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
      show Finsupp.single (j, r) a = pair (Finsupp.single j a) (Finsupp.single r 1) by rw [pair_single, mul_one],
      mapPair_pair, pair_apply]
    rfl
  refine .of_sum (X := fun ν => (X' ν).tensor R) g' ((GlRep.isHom_sigmaProdDistrib X' R).comp (hg.tensor
    (GlRep.isHom_id R))) (k' := fun _ x => κ x.2) (c := fun _ => c) (fun u s => ?_)
      (fun ν => h ν (hT ν ν.2).1 (hT ν ν.2).2 _ (X' ν) (hX' ν))
      ⟨fun x => e ⟨⟨x.1.1, hT x.1.1 x.1.2⟩, x.2⟩, he.comp ?_⟩
  · -- the weights: `c` on `X ⊗ holeRep`, and `κ` on `R`
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, Finsupp.add_apply, hu, hv, map_add, Finsupp.add_apply, mul_add]
    | single x a =>
      obtain ⟨j, r⟩ := x
      have h1 : wtOp K (fun x : (J × SymIndex p b) × B => c + κ x.2) (Finsupp.single (j, r) a) =
          ((c + κ r : ℤ) : K) • Finsupp.single (j, r) a := by
        ext y
        rw [wtOp_apply, Finsupp.smul_apply, smul_eq_mul]
        by_cases hy : (j, r) = y
        · rw [← hy]
        · rw [Finsupp.single_eq_of_ne (Ne.symm hy), mul_zero, mul_zero]
      rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul, hg1]
      by_cases hr : r = s.2.2
      · rw [hr]
        push_cast
        ring
      · rw [Finsupp.single_eq_of_ne (Ne.symm hr)]
        ring
  · rintro ⟨⟨ν, hν⟩, x⟩ ⟨⟨ν', hν'⟩, x'⟩ h1
    obtain ⟨h2, h3⟩ := Sigma.mk.inj_iff.mp h1
    obtain rfl : ν = ν' := congrArg Subtype.val h2
    obtain rfl := eq_of_heq h3
    rfl

end Step

end W1Infinity.BRST
