module

public import VertexAlgebraTools.Representations.SymmetricAlgebra
public import VertexAlgebraTools.Representations.BranchingExistence

import VertexAlgebraTools.Representations.ContravariantTypes

/-!
# The existence half of the Pieri rule for `𝔤𝔩(M|L)`

Let `ρ` be a representation of `𝔤𝔩(I')` of covariant type `r`, and `Sym^b(V')` a symmetric power of the defining
representation `V'`. The Pieri rule of `Representations.PieriRule` says that `ρ ⊗ Sym^b(V')` is a direct sum, without
repetition, of representations of covariant types `s`, where `s/r` is a horizontal strip with `b` cells. This file shows
that **every such diagram `s` in the hook occurs**. The field has characteristic zero.

* `IsCovariant.mem_of_tensor_sym`: the existence half of the Pieri rule.
* `IsContravariant.mem_of_tensor_sym`: the same for contravariant types and `Sym^b(V'^*)`.

*Proof* (from the branching rule). Adjoin an even index `z` to `I'` (the index set `Option I'`, with `z = none`),
and let `t` be the diagram with the rows `s_0, r_0, r_1, …`. It belongs to the hook of `I = I' ⊔ {z}`, `t/s` is a
horizontal strip and `t` without its first row is `r`. Let `X` be a representation of `𝔤𝔩(I)` of covariant type `t`. By
the existence half of the branching rule (`IsCovariant.mem_of_restrict`) its restriction to `𝔤𝔩(I')` contains the types
`r` and `s`; the matrix unit `E_zz` acts on them by `t_0` and by `t_0 - b`. The summand `W` of the type `r` is
annihilated by the matrix units `E_za`, because no eigenvalue of `E_zz` is larger than `t_0`. The operators `B_a =
E_az`, `a ∈ I'`, supercommute, and the value `u ↦ u(B) w` of a polynomial `u` at these operators (`evalOp` of
`Representations.SymmetricAlgebra`) gives a map `μ : S(V') ⊗ W → X` that commutes with `𝔤𝔩(I')` (`op_mul_evalOp`). Its
image contains `W` and is mapped to itself by the `B_a`, so it is all of `X` (`SatisfiesRelations.eq_top`). The
projection of `X` to the summand of the type `s` vanishes on the image of the polynomials of a degree other than `b`,
because `E_zz` has another eigenvalue there (`degree_mul_evalOp`). If `s` did not occur in `Sym^b(V') ⊗ W`, the
projection would vanish on the image of the degree `b` too, by Schur's lemma, so it would be zero. But it is not.

*Sources.* This is a case of the Littlewood–Richardson rule for the tensor products of these representations, see
T. Heidersdorf, arXiv:1406.0444, §1. For `b = 1` it is (2.6) of E. Mukhin, B. Vicedo and C. A. S. Young,
arXiv:1404.3526.
-/

@[expose] public section

noncomputable section

universe u

namespace VertexAlgebraTools

open LinearOPE

namespace GlRep

/-! ### Polynomials in supercommuting operators -/

section Evaluation

variable {K : Type*} [Field K] [CharZero K] {R : Type*} [Fintype R] [DecidableEq R] {q : R → Parity}

omit [CharZero K] in
/-- **A monomial is the product of a variable and of a monomial of smaller degree**, up to a sign. -/
theorem mulAll_single_sub {b : ℕ} (m : SymIndex q (b + 1)) {r : R} (hr : m.1 r ≠ 0) :
    mulAll K q r (Finsupp.single ⟨b, m.1 - Pi.single r 1, m.2.sub hr⟩ 1) =
      moveSign K q r (m.1 - Pi.single r 1) • Finsupp.single ⟨b + 1, m⟩ 1 := by
  refine allIncl_injective K q ?_
  rw [allIncl_mulAll, allIncl_single, mulVar_single, map_smul, allIncl_single, Finsupp.smul_single, smul_eq_mul,
    sub_add_single hr]
  congr 1
  -- the variable can be multiplied: an odd variable has the exponent zero after the derivative
  have h1 : upCoeff K (q r) ((m.1 - Pi.single r 1 : R → ℕ) r) = 1 := by
    cases h : q r
    · rfl
    · have h2 := m.2.1 r h
      have h3 : (m.1 - Pi.single r 1 : R → ℕ) r = 0 := by
        simp only [Pi.sub_apply, Pi.single_eq_same]
        omega
      rw [h3]
      rfl
  rw [h1, one_mul, mul_one]

omit [CharZero K] in
/-- **Induction over the polynomials**: a subspace of the symmetric algebra that contains `1` and is mapped to itself by
the multiplications with the variables is the whole symmetric algebra. -/
theorem symAll_induction {S : Submodule K ((Σ b, SymIndex q b) →₀ K)} (h1 : Finsupp.single (symOne q) 1 ∈ S)
    (h2 : ∀ r u, u ∈ S → mulAll K q r u ∈ S) (u : (Σ b, SymIndex q b) →₀ K) : u ∈ S := by
  have h3 : ∀ b (m : SymIndex q b), Finsupp.single (⟨b, m⟩ : Σ b, SymIndex q b) (1 : K) ∈ S := by
    intro b
    induction b with
    | zero =>
      intro m
      have h4 : m = (symOne q).2 := Subtype.ext (funext fun i => by
        have h5 := m.2.2
        have h6 : m.1 i ≤ ∑ j, m.1 j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        change m.1 i = 0
        omega)
      rw [h4]
      exact h1
    | succ b ih =>
      intro m
      obtain ⟨r, hr⟩ : ∃ r, m.1 r ≠ 0 := by
        by_contra h
        push Not at h
        have h5 := m.2.2
        simp only [h, Finset.sum_const_zero] at h5
        exact absurd h5 (Nat.succ_ne_zero b).symm
      have h6 := S.smul_mem (moveSign K q r (m.1 - Pi.single r 1)) (h2 r _ (ih ⟨_, m.2.sub hr⟩))
      rwa [mulAll_single_sub m hr, smul_smul, moveSign_mul_self, one_smul] at h6
  rw [← Finsupp.sum_single u]
  exact Submodule.finsuppSum_mem _ _ _ _ fun ⟨b, m⟩ _ => by
    rw [← mul_one (u ⟨b, m⟩), ← smul_eq_mul, ← Finsupp.smul_single]
    exact S.smul_mem _ (h3 b m)

variable {V : Type*} [AddCommGroup V] [Module K V] {B : R → Module.End K V}
  (hB : ∀ r r' v, B r (B r' v) = Parity.koszulSign K (q r) (q r') • B r' (B r v))
include hB

/-- **Matrix units and polynomials in operators.** Let the operator `A` satisfy the relation of the matrix unit `E_cd`
with the operators `B_r`: `A B_r = (-1)^((|c|+|d|)|r|) B_r A + δ_dr B_c`. Then `A u(B) = u'(B) A + (E_cd u)(B)` for
every polynomial `u`, where `u'` is the image of `u` under the sign operator for `|c| + |d|`. -/
theorem op_mul_evalOp {c d : R} {A : Module.End K V}
    (hA : ∀ r v, A (B r v) = Parity.koszulSign K (q c + q d) (q r) • B r (A v) + if d = r then B c v else 0)
    (u : (Σ b, SymIndex q b) →₀ K) :
    A * evalOp q B u = evalOp q B ((symAll K q).signOp (q c + q d) u) * A +
      evalOp q B ((symAll K q).op (c, d) u) := by
  let S : Submodule K ((Σ b, SymIndex q b) →₀ K) :=
    { carrier := {u | A * evalOp q B u = evalOp q B ((symAll K q).signOp (q c + q d) u) * A +
        evalOp q B ((symAll K q).op (c, d) u)}
      add_mem' := fun {u v} hu hv => by
        simp only [Set.mem_ofPred_eq, map_add, mul_add, add_mul] at hu hv ⊢
        rw [hu, hv]
        abel
      zero_mem' := by simp
      smul_mem' := fun a u hu => by
        simp only [Set.mem_ofPred_eq, map_smul, mul_smul_comm, smul_mul_assoc] at hu ⊢
        rw [hu, smul_add] }
  refine symAll_induction (S := S) ?_ (fun r u hu => ?_) u
  · -- the polynomial `1`
    change A * evalOp q B _ = evalOp q B ((symAll K q).signOp (q c + q d) _) * A + evalOp q B ((symAll K q).op _ _)
    have h0 : (symAll K q).par (symOne q) = .even := by
      change (sym K q (symOne q).1).par (symOne q).2 = .even
      rw [sym_par]
      simp [weightParity, sym_wt, symOne]
    rw [symAll_op_one, map_zero, add_zero, signOp_single, h0, Parity.koszulSign_even_right, mul_one, evalOp_one,
      mul_one, one_mul]
  · -- the product with a variable
    change A * evalOp q B (mulAll K q r u) = evalOp q B ((symAll K q).signOp (q c + q d) (mulAll K q r u)) * A +
      evalOp q B ((symAll K q).op (c, d) (mulAll K q r u))
    change A * evalOp q B u = _ at hu
    have hAB : A * B r = Parity.koszulSign K (q c + q d) (q r) • (B r * A) + if d = r then B c else 0 :=
      LinearMap.ext fun v => by
        rw [mul_apply_eq_comp, hA, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp]
        split_ifs <;> rfl
    rw [symAll_signOp_mulAll, symAll_op_mulAll, map_smul, map_add, map_smul, evalOp_mulAll hB, evalOp_mulAll hB,
      evalOp_mulAll hB, ← mul_assoc, hAB]
    by_cases hdr : d = r
    · rw [ite_eq_left hdr, ite_eq_left hdr, evalOp_mulAll hB]
      rw [add_mul, smul_mul_assoc, mul_assoc, hu]
      simp only [mul_add, smul_add, smul_mul_assoc, mul_assoc]
      abel
    · rw [ite_eq_right hdr, ite_eq_right hdr, map_zero, add_zero, add_zero, smul_mul_assoc, mul_assoc, hu]
      simp only [mul_add, smul_add, smul_mul_assoc, mul_assoc]

/-- **A diagonal operator and polynomials in operators.** Let `A B_r = B_r A + c B_r` for all `r`. Then
`A u(B) = u(B) A + c (N u)(B)` for every polynomial `u`, where `N` multiplies a polynomial of the degree `b` by `b`. -/
theorem degree_mul_evalOp {A : Module.End K V} {c : K} (hA : ∀ r v, A (B r v) = B r (A v) + c • B r v)
    (u : (Σ b, SymIndex q b) →₀ K) :
    A * evalOp q B u = evalOp q B u * A +
      c • evalOp q B (wtOp K (fun s : Σ b, SymIndex q b => ∑ i, (s.2.1 i : ℤ) * (fun _ => (1 : ℤ)) i) u) := by
  let N := wtOp K (fun s : Σ b, SymIndex q b => ∑ i, (s.2.1 i : ℤ) * (fun _ => (1 : ℤ)) i)
  let S : Submodule K ((Σ b, SymIndex q b) →₀ K) :=
    { carrier := {u | A * evalOp q B u = evalOp q B u * A + c • evalOp q B (N u)}
      add_mem' := fun {u v} hu hv => by
        simp only [Set.mem_ofPred_eq, map_add, mul_add, add_mul, smul_add] at hu hv ⊢
        rw [hu, hv]
        abel
      zero_mem' := by simp
      smul_mem' := fun a u hu => by
        simp only [Set.mem_ofPred_eq, map_smul, mul_smul_comm, smul_mul_assoc] at hu ⊢
        rw [hu, smul_add, smul_comm a c] }
  refine symAll_induction (S := S) ?_ (fun r u hu => ?_) u
  · -- the polynomial `1` has the degree zero
    change A * evalOp q B _ = evalOp q B _ * A + c • evalOp q B (N _)
    have h0 : N (Finsupp.single (symOne q) 1) = 0 := by
      ext s
      rw [wtOp_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h
        simp [symOne]
      · rw [mul_zero, Finsupp.zero_apply]
    rw [h0, map_zero, smul_zero, add_zero, evalOp_one, mul_one, one_mul]
  · change A * evalOp q B u = _ at hu
    change A * evalOp q B (mulAll K q r u) = evalOp q B (mulAll K q r u) * A + c • evalOp q B (N (mulAll K q r u))
    have hAB : A * B r = B r * A + c • B r := LinearMap.ext fun v => by
      rw [mul_apply_eq_comp, hA, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp]
    rw [wtOp_mulAll, evalOp_mulAll hB, map_add, map_smul, evalOp_mulAll hB, evalOp_mulAll hB, ← mul_assoc, hAB,
      add_mul, mul_assoc, hu]
    simp only [Int.cast_one, one_smul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
    abel

end Evaluation

/-! ### The operators of the additional index -/

section Adjoin

variable {K : Type*} [Field K] {I' : Type u} {q : I' → Parity}

/-- The indices other than `z` are the indices of `I'`. -/
theorem ne_none_iff_mem_range (i : Option I') : i ≠ none ↔ i ∈ Set.range some :=
  ⟨fun h => Option.ne_none_iff_exists'.mp h |>.imp fun _ h => h.symm, fun ⟨_, h⟩ => h ▸ Option.some_ne_none _⟩

variable [DecidableEq I'] {J : Type*} (X : GlRep K (oneParity q) J)

/-- **The operators `B_a = E_az` supercommute.** -/
theorem op_some_none_comm (a a' : I') (v : J →₀ K) :
    X.op (some a, none) (X.op (some a', none) v) =
      Parity.koszulSign K (q a) (q a') • X.op (some a', none) (X.op (some a, none) v) := by
  rw [X.op_op]
  have h1 : glSign K (oneParity q) (some a, none) (some a', none) = Parity.koszulSign K (q a) (q a') := by
    change Parity.koszulSign K (q a + .even) (q a' + .even) = _
    rw [Parity.add_even, Parity.add_even]
  simp only [reduceCtorEq, ite_false, smul_zero, sub_zero, add_zero, h1]

/-- **The matrix units of `𝔤𝔩(I')` and the operators `B_a`**: `E_cd B_a = (-1)^((|c|+|d|)|a|) B_a E_cd + δ_da B_c`. -/
theorem op_some_some_some_none (c d a : I') (v : J →₀ K) :
    X.op (some c, some d) (X.op (some a, none) v) =
      Parity.koszulSign K (q c + q d) (q a) • X.op (some a, none) (X.op (some c, some d) v) +
        if d = a then X.op (some c, none) v else 0 := by
  rw [X.op_op]
  have h1 : glSign K (oneParity q) (some c, some d) (some a, none) = Parity.koszulSign K (q c + q d) (q a) := by
    change Parity.koszulSign K (q c + q d) (q a + .even) = _
    rw [Parity.add_even]
  simp only [Option.some.injEq, reduceCtorEq, ite_false, smul_zero, sub_zero, h1]

/-- **The matrix unit `E_zz` and the operators `B_a`**: `E_zz B_a = B_a E_zz - B_a`. -/
theorem op_none_none_some_none (a : I') (v : J →₀ K) :
    X.op (none, none) (X.op (some a, none) v) =
      X.op (some a, none) (X.op (none, none) v) + (-1 : K) • X.op (some a, none) v := by
  rw [X.op_op]
  have h1 : glSign K (oneParity q) (none, none) (some a, none) = 1 := by
    change Parity.koszulSign K (.even + .even) (q a + .even) = 1
    rw [Parity.add_even, Parity.koszulSign_even_left]
  simp only [reduceCtorEq, ite_false, ite_true, h1, one_smul, zero_sub, neg_one_smul]

end Adjoin

/-! ### Auxiliary statements -/

section Aux

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {p : I → Parity} {J J' : Type*}

/-- **A horizontal strip has at most as many cells as the first row of the larger diagram**, because its cells are in
different columns. -/
theorem IsHorizontalStrip.card_le_add {k t : YoungDiagram} (h : IsHorizontalStrip k t) :
    t.card ≤ k.card + t.rowLen 0 := by
  rw [youngDiagram_card_eq_sum_colLen (le_refl (t.rowLen 0)),
    youngDiagram_card_eq_sum_colLen ((youngDiagram_le_iff_rowLen.mp h.1) 0)]
  calc ∑ j ∈ Finset.range (t.rowLen 0), t.colLen j ≤ ∑ j ∈ Finset.range (t.rowLen 0), (k.colLen j + 1) :=
        Finset.sum_le_sum fun j _ => h.2 j
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- **A shift of the parities of the first factor** does not change the multiplicities of a tensor product: the map
`u ⊗ v ↦ u ⊗ (-1)^(q|v|) v` is an isomorphism. -/
theorem mult_shift_tensor (σ : GlRep K p J) (τ : GlRep K p J') (q : Parity) (o : List I) (k : YoungDiagram) :
    ((σ.shift q).tensor τ).mult o k = (σ.tensor τ).mult o k := by
  let F : (J × J' →₀ K) ≃ₗ[K] (J × J' →₀ K) := LinearEquiv.ofInvolutive (mapPair LinearMap.id (τ.signOp q)) fun v =>
    LinearMap.congr_fun (linearMap_ext_coordTensor (f := mapPair LinearMap.id (τ.signOp q) ∘ₗ
      mapPair LinearMap.id (τ.signOp q)) (g := LinearMap.id) fun u w => by
        rw [LinearMap.comp_apply, mapPair_coordTensor, mapPair_coordTensor, LinearMap.id_apply, LinearMap.id_apply,
          signOp_self, LinearMap.id_apply]) v
  refine mult_of_equiv F fun x v => ?_
  refine LinearMap.congr_fun (linearMap_ext_coordTensor (f := F.toLinearMap ∘ₗ ((σ.shift q).tensor τ).op x)
    (g := (σ.tensor τ).op x ∘ₗ F.toLinearMap) fun u w => ?_) v
  change mapPair LinearMap.id (τ.signOp q) (((σ.shift q).tensor τ).op x (coordTensor u w)) =
    (σ.tensor τ).op x (mapPair LinearMap.id (τ.signOp q) (coordTensor u w))
  rw [tensor_op, map_add, mapPair_coordTensor, mapPair_coordTensor, mapPair_coordTensor, tensor_op, shift_signOp,
    shift_op, LinearMap.id_apply, LinearMap.id_apply, op_signOp, coordTensor_smul_left, coordTensor_smul_right,
    Parity.koszulSign_comm K q]
  rfl

variable [CharZero K]

/-- **Schur's lemma**: a linear map between representations of different covariant types that commutes with the
matrix units is zero. -/
theorem IsCovariant.eq_zero_of_ne {σ : GlRep K p J} {τ : GlRep K p J'} {l m : YoungDiagram} (hσ : σ.IsCovariant l)
    (hτ : τ.IsCovariant m) (hlm : l ≠ m) {f : (J →₀ K) →ₗ[K] (J' →₀ K)} (hf : ∀ x v, f (σ.op x v) = τ.op x (f v)) :
    f = 0 := by
  by_contra hf0
  -- the kernel and the image are invariant, so `f` is bijective and the types agree
  have h1 : LinearMap.ker f = ⊥ := by
    rcases hσ.1.2 (LinearMap.ker f) fun x v hv => by rw [LinearMap.mem_ker, hf, LinearMap.mem_ker.mp hv, map_zero]
      with h | h
    · exact h
    · exact absurd (LinearMap.ker_eq_top.mp h) hf0
  have h2 : LinearMap.range f = ⊤ := by
    rcases hτ.1.2 (LinearMap.range f) fun x v ⟨u, hu⟩ => ⟨σ.op x u, by rw [hf, hu]⟩ with h | h
    · exact absurd (LinearMap.range_eq_bot.mp h) hf0
    · exact h
  let g := LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp h1, LinearMap.range_eq_top.mp h2⟩
  exact hlm ((hσ.of_equiv g hf).unique hτ)

end Aux

/-! ### The value map -/

section ValueMap

variable {K : Type*} [Field K] [CharZero K] {I' : Type u} [DecidableEq I'] [Fintype I'] {q : I' → Parity}
  {J W : Type*} (X : GlRep K (oneParity q) J) (ι : (W →₀ K) →ₗ[K] (J →₀ K))

/-- **The value map** `μ : S(V') ⊗ W → X`, `u ⊗ w ↦ u(B) ι(w)`, where `B_a = E_az` and `S(V')` is the symmetric
algebra of the defining representation of `𝔤𝔩(I')`. -/
def evalMap : ((Σ b, SymIndex q b) × W →₀ K) →ₗ[K] (J →₀ K) :=
  liftPair (LinearMap.lcomp K (J →₀ K) ι ∘ₗ evalOp q fun a => X.op (some a, none))

omit [CharZero K] in
/-- The value map on a tensor product. -/
theorem evalMap_coordTensor (u : (Σ b, SymIndex q b) →₀ K) (w : W →₀ K) :
    evalMap X ι (coordTensor u w) = evalOp q (fun a => X.op (some a, none)) u (ι w) := by
  rw [evalMap, liftPair_coordTensor]
  rfl

/-- **The value map commutes with `𝔤𝔩(I')`**, if `ι` does. -/
theorem evalMap_op {Y : GlRep K q W} (hι : ∀ x w, ι (Y.op x w) = X.op (some x.1, some x.2) (ι w)) (x : I' × I')
    (y : (Σ b, SymIndex q b) × W →₀ K) :
    evalMap X ι (((symAll K q).tensor Y).op x y) = X.op (some x.1, some x.2) (evalMap X ι y) := by
  refine LinearMap.congr_fun (linearMap_ext_coordTensor (f := evalMap X ι ∘ₗ ((symAll K q).tensor Y).op x)
    (g := X.op (some x.1, some x.2) ∘ₗ evalMap X ι) fun u w => ?_) y
  have h1 := LinearMap.congr_fun (op_mul_evalOp (op_some_none_comm X) (c := x.1) (d := x.2)
    (A := X.op (some x.1, some x.2)) (fun r v => op_some_some_some_none X x.1 x.2 r v) u) (ι w)
  rw [mul_apply_eq_comp, LinearMap.add_apply, mul_apply_eq_comp] at h1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tensor_op, map_add, evalMap_coordTensor, evalMap_coordTensor,
    evalMap_coordTensor, hι, h1, add_comm]

/-- The value map turns the variable `e_a` into the operator `B_a`: `μ(e_a u ⊗ w) = B_a μ(u ⊗ w)`. -/
theorem op_some_none_evalMap (a : I') (y : (Σ b, SymIndex q b) × W →₀ K) :
    X.op (some a, none) (evalMap X ι y) = evalMap X ι (mapPair (mulAll K q a) LinearMap.id y) := by
  refine LinearMap.congr_fun (linearMap_ext_coordTensor (f := X.op (some a, none) ∘ₗ evalMap X ι)
    (g := evalMap X ι ∘ₗ mapPair (mulAll K q a) LinearMap.id) fun u w => ?_) y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mapPair_coordTensor, LinearMap.id_apply, evalMap_coordTensor,
    evalMap_coordTensor, evalOp_mulAll (op_some_none_comm X), mul_apply_eq_comp]

/-- **The image of a monomial of degree `b`** is an eigenvector of `E_zz` with the eigenvalue `c - b`, if `ι` maps to
the eigenspace of `E_zz` with the eigenvalue `c`. -/
theorem op_none_evalMap {c : K} (hc : ∀ w, X.op (none, none) (ι w) = c • ι w) {b : ℕ} (m : SymIndex q b)
    (w : W →₀ K) :
    X.op (none, none) (evalMap X ι (coordTensor (Finsupp.single ⟨b, m⟩ 1) w)) =
      (c - b) • evalMap X ι (coordTensor (Finsupp.single ⟨b, m⟩ 1) w) := by
  have h1 := LinearMap.congr_fun (degree_mul_evalOp (op_some_none_comm X) (A := X.op (none, none)) (c := -1)
    (fun r v => op_none_none_some_none X r v) (Finsupp.single ⟨b, m⟩ 1)) (ι w)
  have h2 : wtOp K (fun s : Σ b, SymIndex q b => ∑ i, (s.2.1 i : ℤ) * (fun _ => (1 : ℤ)) i)
      (Finsupp.single ⟨b, m⟩ 1) = (b : K) • Finsupp.single ⟨b, m⟩ 1 := by
    ext s
    rw [wtOp_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs with h
    · subst h
      simp only [mul_one]
      rw [← Nat.cast_sum, m.2.2]
      push_cast
      ring
    · rw [mul_zero, mul_zero]
  rw [mul_apply_eq_comp, LinearMap.add_apply, mul_apply_eq_comp] at h1
  rw [evalMap_coordTensor, h1, hc, map_smul, LinearMap.smul_apply, h2, map_smul, LinearMap.smul_apply, smul_smul,
    sub_smul]
  simp only [neg_one_mul, neg_smul]
  abel

/-- **The value map is surjective** for an irreducible representation `X`, if `ι` is a nonzero map to the eigenspace of
`E_zz` with the eigenvalue `c` that commutes with `𝔤𝔩(I')`, and whose image is annihilated by the `E_za`. The image of
the value map contains the image of `ι` and is mapped to itself by the operators `B_a`; the image of `ι` is mapped to
itself by all other matrix units. -/
theorem evalMap_surjective (hX : X.IsIrreducible) {Y : GlRep K q W}
    (hι : ∀ x w, ι (Y.op x w) = X.op (some x.1, some x.2) (ι w)) (h0 : LinearMap.range ι ≠ ⊥) {c : K}
    (hc : ∀ w, X.op (none, none) (ι w) = c • ι w) (hraise : ∀ a w, X.op (none, some a) (ι w) = 0) :
    Function.Surjective (evalMap X ι) := by
  refine LinearMap.range_eq_top.mp (X.satisfies_op.eq_top hX.family (fun x => x.1 ≠ none ∧ x.2 = none)
    (W := LinearMap.range ι) (fun x hx v hv => ?_) (fun x hx v hv => ?_) (fun v hv => ?_) h0)
  · obtain ⟨w, rfl⟩ := hv
    obtain ⟨x1, x2⟩ := x
    cases x2 with
    | none =>
      obtain rfl : x1 = none := by
        by_contra h
        exact hx ⟨h, rfl⟩
      exact ⟨c • w, by rw [map_smul, hc]⟩
    | some b =>
      cases x1 with
      | none => exact ⟨0, by rw [map_zero, hraise]⟩
      | some a => exact ⟨Y.op (a, b) w, hι (a, b) w⟩
  · obtain ⟨y, rfl⟩ := hv
    obtain ⟨x1, x2⟩ := x
    obtain ⟨h1, rfl⟩ := hx
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp h1
    exact ⟨_, (op_some_none_evalMap X ι a y).symm⟩
  · obtain ⟨w, rfl⟩ := hv
    refine ⟨coordTensor (Finsupp.single (symOne q) 1) w, ?_⟩
    rw [evalMap_coordTensor, evalOp_one]
    rfl

end ValueMap

/-! ### The theorem -/

section Theorem

variable {K : Type*} [Field K] [CharZero K] {I' : Type u} [DecidableEq I'] [Fintype I'] {q : I' → Parity}

/-- **The existence half of the Pieri rule.** Let `ρ` be a representation of `𝔤𝔩(I')` of covariant type `r`, and let
`s` be a diagram of the hook such that `s/r` is a horizontal strip with `b` cells. Then `s` is one of the types of every
decomposition of `ρ ⊗ Sym^b(V')`, where `V'` is the defining representation. -/
theorem IsCovariant.mem_of_tensor_sym {J : Type*} {ρ : GlRep K q J} {r s : YoungDiagram} (hρ : ρ.IsCovariant r)
    {b : ℕ} {T : Finset YoungDiagram} (hT : (ρ.tensor (sym K q b)).IsSumCovariant fun s : T => (s : YoungDiagram))
    (hrs : IsHorizontalStrip r s) (hb : s.card = r.card + b) (hs : InHook q s) : s ∈ T := by
  classical
  by_contra hsT0
  -- the index set `I' ⊔ {z}` and the diagram `t` with the rows `s_0, r_0, r_1, …`
  have he : Function.Injective (some : I' → Option I') := Option.some_injective _
  have hz : ∀ i : Option I', i ≠ none ↔ i ∈ Set.range some := ne_none_iff_mem_range
  have hpz : oneParity q none = .even := rfl
  have hc := count_add_one he hz hpz
  obtain ⟨t, ht1, ht2⟩ := exists_innerPart_eq r (youngDiagram_le_iff_rowLen.mp hrs.1 0)
  have hrH : InHook q r := InHook.of_le hs hrs.1
  have htH : InHook (oneParity q) t := fun h => hrH (by
    rw [hc.1, hc.2] at h
    rw [← ht1]
    exact mem_innerPart.mpr h)
  have hrt : IsHorizontalStrip r t := ht1 ▸ isHorizontalStrip_innerPart_one t
  have hst : IsHorizontalStrip s t := isHorizontalStrip_iff_rowLen.mpr fun i => by
    have h1 : ∀ j, t.rowLen (j + 1) = r.rowLen j := fun j => by
      rw [← ht1, rowLen_innerPart, Nat.sub_zero]
    have h2 := isHorizontalStrip_iff_rowLen.mp hrs
    rcases i with _ | j
    · exact ⟨ht2.ge, by rw [h1]; exact (h2 0).1⟩
    · rw [h1, h1]
      exact ⟨(h2 j).2, (h2 (j + 1)).1⟩
  have htc : t.card = t.rowLen 0 + r.card := by
    rw [← firstLen_add_card .even t]
    change t.rowLen 0 + (innerPart t 1 0).card = _
    rw [ht1]
  -- a representation `X` of the type `t`, its restriction, and the summands of the types `r` and `s`
  obtain ⟨n, X, hX⟩ := exists_isCovariant K htH
  obtain ⟨Tt, hTt, dY, Y, Φ, hY, hΦ, hzz⟩ := hX.restrict he hz hpz
  have hrT : r ∈ Tt := hX.mem_of_restrict he hz hpz hY hΦ hrt hrH
  have hsT : s ∈ Tt := hX.mem_of_restrict he hz hpz hY hΦ hst hs
  let ι : (Fin (dY ⟨r, hrT⟩) →₀ K) →ₗ[K] (Fin n →₀ K) :=
    (Φ.symm : ((Σ k, Fin (dY k)) →₀ K) →ₗ[K] (Fin n →₀ K)) ∘ₗ sigmaIncl K (fun k : Tt => Fin (dY k)) ⟨r, hrT⟩
  let P : (Fin n →₀ K) →ₗ[K] (Fin (dY ⟨s, hsT⟩) →₀ K) :=
    sigmaProj K (fun k : Tt => Fin (dY k)) ⟨s, hsT⟩ ∘ₗ (Φ : (Fin n →₀ K) →ₗ[K] ((Σ k, Fin (dY k)) →₀ K))
  have hι : ∀ x w, ι ((Y ⟨r, hrT⟩).op x w) = X.op (some x.1, some x.2) (ι w) := fun x w => by
    change Φ.symm (sigmaIncl K _ _ _) = _
    have h1 := hΦ.symm.map_op x (sigmaIncl K (fun k : Tt => Fin (dY k)) ⟨r, hrT⟩ w)
    simp only [LinearEquiv.coe_coe] at h1
    rw [(isHom_sigmaIncl Y ⟨r, hrT⟩).map_op x w, h1]
    rfl
  have hP : ∀ x v, P (X.op (some x.1, some x.2) v) = (Y ⟨s, hsT⟩).op x (P v) := fun x v => by
    change sigmaProj K _ _ (Φ ((X.restrict he).op x v)) = _
    have h1 := hΦ.map_op x v
    simp only [LinearEquiv.coe_coe] at h1
    rw [h1, (isHom_sigmaProj Y ⟨s, hsT⟩).map_op x (Φ v)]
    rfl
  -- the eigenvalues of `E_zz`: `t_0` on the summand `r`, `|t| - |s|` on the summand `s`, at most `t_0` everywhere
  have hιz : ∀ w, X.op (none, none) (ι w) = (t.rowLen 0 : K) • ι w := fun w => Φ.injective (by
    ext ⟨k, j⟩
    rw [hzz, map_smul, Finsupp.smul_apply, smul_eq_mul]
    change _ * Φ (Φ.symm _) _ = _ * Φ (Φ.symm _) _
    rw [LinearEquiv.apply_symm_apply]
    by_cases hk : k = ⟨r, hrT⟩
    · subst hk
      rw [htc]
      push_cast
      ring
    · rw [sigmaIncl_apply_of_ne (Ne.symm hk), mul_zero, mul_zero])
  have hPz : ∀ v, P (X.op (none, none) v) = ((t.card : K) - s.card) • P v := fun v => by
    ext j
    change Φ _ ⟨⟨s, hsT⟩, j⟩ = _
    rw [hzz, Finsupp.smul_apply, smul_eq_mul]
    rfl
  have hraise : ∀ a w, X.op (none, some a) (ι w) = 0 := fun a w => by
    -- the vector has the eigenvalue `t_0 + 1` of `E_zz`, which does not occur
    have h1 : X.op (none, none) (X.op (none, some a) (ι w)) = ((t.rowLen 0 : K) + 1) • X.op (none, some a) (ι w) := by
      rw [X.op_op]
      have h2 : glSign K (oneParity q) (none, none) (none, some a) = 1 := by
        change Parity.koszulSign K (.even + .even) (.even + q a) = 1
        rw [Parity.add_even, Parity.koszulSign_even_left]
      simp only [ite_true, reduceCtorEq, ite_false, h2, one_smul, sub_zero, hιz, map_smul, add_smul]
    refine Φ.injective (Finsupp.ext fun k => ?_)
    have h3 := hzz (X.op (none, some a) (ι w)) k
    rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul] at h3
    have h4 := IsHorizontalStrip.card_le_add (hTt k.1 k.1.2)
    have h5 : ((t.rowLen 0 : K) + 1 - ((t.card : K) - k.1.1.card)) * Φ (X.op (none, some a) (ι w)) k = 0 := by
      rw [sub_mul, h3, sub_self]
    have h6 : ((t.rowLen 0 : K) + 1 - ((t.card : K) - k.1.1.card)) ≠ 0 := by
      have h7 : ((t.rowLen 0 : ℤ) + 1 - ((t.card : ℤ) - k.1.1.card)) ≠ 0 := by omega
      exact_mod_cast h7
    rw [map_zero, Finsupp.zero_apply]
    exact (mul_eq_zero.mp h5).resolve_left h6
  have h0 : LinearMap.range ι ≠ ⊥ := by
    obtain ⟨j⟩ := (hY ⟨r, hrT⟩).1.1
    refine (Submodule.ne_bot_iff _).mpr ⟨ι (Finsupp.single j 1), ⟨_, rfl⟩, fun h => ?_⟩
    have h1 : sigmaIncl K (fun k : Tt => Fin (dY k)) ⟨r, hrT⟩ (Finsupp.single j (1 : K)) = 0 := by
      have h2 := congrArg Φ h
      rwa [map_zero, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h2
    exact Finsupp.single_ne_zero.mpr one_ne_zero ((sigmaIncl_injective _) (h1.trans (map_zero _).symm))
  -- the value map is surjective
  have hsurj := evalMap_surjective X ι hX.1 hι h0 hιz hraise
  -- the decomposition of `Y_r ⊗ Sym^b(V')` does not contain the type `s`, since `ρ ⊗ Sym^b(V')` does not
  obtain ⟨T', -, d', X', hX', hiso'⟩ := (hY ⟨r, hrT⟩).tensor_sym b
  have hsT' : s ∉ T' := fun h => hsT0 (by
    obtain ⟨dX, XX, hXX, f, hf⟩ := hT
    obtain ⟨q₀, hq₀⟩ := hρ.exists_equivalent (hY ⟨r, hrT⟩)
    have h1 := mult_sigma_of_mem hX' (isOrder_evenOdd q) h
    rw [← hiso'.mult_eq] at h1
    have h2 : (ρ.tensor (sym K q b)).mult (evenOdd q) s = 1 :=
      ((hq₀.tensor (Equivalent.refl (sym K q b))).mult_eq.trans (mult_shift_tensor _ _ q₀ _ _)).trans h1
    rw [mult_of_equiv f hf.map_op] at h2
    exact (mult_sigma_le_one hXX (isOrder_evenOdd q) hs).2 (by rw [h2]; exact one_ne_zero))
  -- the isomorphism `Sym^b(V') ⊗ Y_r ≅ ⊕_k X'_k`
  obtain ⟨g1, hg1⟩ := tensor_comm (sym K q b) (Y ⟨r, hrT⟩)
  obtain ⟨g2, hg2⟩ := hiso'
  let G := g1.trans g2
  have hG : ((sym K q b).tensor (Y ⟨r, hrT⟩)).IsHom (sigma X') G := hg2.comp hg1
  -- the value map on the polynomials of the degree `b`
  let μb : (SymIndex q b × Fin (dY ⟨r, hrT⟩) →₀ K) →ₗ[K] (Fin n →₀ K) :=
    evalMap X ι ∘ₗ mapPair (sigmaIncl K (fun b => SymIndex q b) b) LinearMap.id
  have hμb : ∀ x y, P (μb (((sym K q b).tensor (Y ⟨r, hrT⟩)).op x y)) = (Y ⟨s, hsT⟩).op x (P (μb y)) := fun x y => by
    have h1 := ((isHom_sigmaIncl (fun b => sym K q b) b).tensor (f := sigmaIncl K (fun b => SymIndex q b) b)
      (g := LinearMap.id) ⟨fun _ _ => rfl, fun _ => rfl⟩ (σ := Y ⟨r, hrT⟩) (σ' := Y ⟨r, hrT⟩)).map_op x y
    refine (congrArg (fun v => P (evalMap X ι v)) h1).trans ?_
    change P (evalMap X ι (((symAll K q).tensor (Y ⟨r, hrT⟩)).op x _)) = _
    rw [evalMap_op X ι hι, hP]
    rfl
  -- by Schur's lemma the projection to the summand `s` vanishes on the image of the degree `b`
  have hPμb : ∀ y, P (μb y) = 0 := fun y => by
    have h1 : ∀ k : T', P ∘ₗ μb ∘ₗ (G.symm : ((Σ k, Fin (d' k)) →₀ K) →ₗ[K] _) ∘ₗ sigmaIncl K _ k = 0 := fun k =>
      (hX' k).eq_zero_of_ne (hY ⟨s, hsT⟩) (fun h => hsT' (by
        have h' : (k : YoungDiagram) = s := h
        exact h' ▸ k.2)) fun x v => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [(isHom_sigmaIncl X' k).map_op]
        have h2 := hG.symm.map_op x (sigmaIncl K (fun k => Fin (d' k)) k v)
        simp only [LinearEquiv.coe_coe] at h2
        erw [h2, hμb]
    have h3 := sum_sigmaProj (G y)
    rw [← G.symm_apply_apply y, ← h3, map_sum, map_sum, map_sum]
    exact Finset.sum_eq_zero fun k _ => LinearMap.congr_fun (h1 k) _
  -- the projection to the summand `s` vanishes on the whole image
  have hPμ : ∀ y, P (evalMap X ι y) = 0 := fun y => by
    induction y using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add y y' h h' => rw [map_add, map_add, h, h', add_zero]
    | single x c =>
      obtain ⟨⟨b', m⟩, j⟩ := x
      have hx : Finsupp.single ((⟨b', m⟩ : Σ b, SymIndex q b), j) c =
          coordTensor (Finsupp.single ⟨b', m⟩ 1) (Finsupp.single j c) := by rw [coordTensor_single, one_mul]
      rw [hx]
      by_cases hbb : b' = b
      · subst hbb
        have h1 := hPμb (coordTensor (Finsupp.single m 1) (Finsupp.single j c))
        change P (evalMap X ι (mapPair _ _ _)) = 0 at h1
        rwa [mapPair_coordTensor, sigmaIncl_single, LinearMap.id_apply] at h1
      · -- another eigenvalue of `E_zz`
        have h1 := op_none_evalMap X ι hιz m (Finsupp.single j c)
        have h2 := hPz (evalMap X ι (coordTensor (Finsupp.single ⟨b', m⟩ 1) (Finsupp.single j c)))
        rw [h1, map_smul] at h2
        have h3 : ((t.rowLen 0 : K) - b' - ((t.card : K) - s.card)) •
            P (evalMap X ι (coordTensor (Finsupp.single ⟨b', m⟩ 1) (Finsupp.single j c))) = 0 := by
          rw [sub_smul, h2, sub_self]
        have h4 : ((t.rowLen 0 : K) - b' - ((t.card : K) - s.card)) ≠ 0 := by
          have h5 : ((t.rowLen 0 : ℤ) - b' - ((t.card : ℤ) - s.card)) ≠ 0 := by omega
          exact_mod_cast h5
        exact (smul_eq_zero.mp h3).resolve_left h4
  -- but the projection is a left inverse of the inclusion of the summand `s`
  obtain ⟨j⟩ := (hY ⟨s, hsT⟩).1.1
  obtain ⟨y, hy⟩ := hsurj (Φ.symm (sigmaIncl K (fun k : Tt => Fin (dY k)) ⟨s, hsT⟩ (Finsupp.single j 1)))
  have h1 := hPμ y
  rw [hy] at h1
  change sigmaProj K _ _ (Φ (Φ.symm _)) = 0 at h1
  rw [LinearEquiv.apply_symm_apply, sigmaProj_sigmaIncl] at h1
  exact Finsupp.single_ne_zero.mpr one_ne_zero h1

/-- **The existence half of the Pieri rule for a representation of the type of one row.** Let `ρ` have the covariant
type `r` and `σ` the covariant type of one row of `b` cells. If `s/r` is a horizontal strip with `b` cells and `s`
belongs to the hook, then `s` is one of the types of every decomposition of `ρ ⊗ σ`. -/
theorem IsCovariant.mem_of_tensor_row {J J' : Type*} {ρ : GlRep K q J} {σ : GlRep K q J'} {r s : YoungDiagram}
    (hρ : ρ.IsCovariant r) {b : ℕ} (hσ : σ.IsCovariant (rowDiagram b)) {T : Finset YoungDiagram}
    (hT : (ρ.tensor σ).IsSumCovariant fun s : T => (s : YoungDiagram)) (hrs : IsHorizontalStrip r s)
    (hb : s.card = r.card + b) (hs : InHook q s) : s ∈ T := by
  -- `σ` is a symmetric power up to a shift of the parities, which does not change the operators of `ρ ⊗ σ`
  obtain ⟨q₀, hq₀⟩ := hσ.exists_equivalent (isCovariant_sym (K := K) hσ.inHook)
  obtain ⟨T', -, hT'⟩ := hρ.tensor_sym (K := K) b
  have h1 := hρ.mem_of_tensor_sym hT' hrs hb hs
  obtain ⟨d', X', hX', f', hf'⟩ := hT'
  obtain ⟨d, X, hX, f, hf⟩ := hT
  have h2 := mult_sigma_of_mem hX' (isOrder_evenOdd q) h1
  rw [← mult_of_equiv f' hf'.map_op, ← mult_of_equiv (ρ := ρ.tensor ((sym K q b).shift q₀))
    (σ := ρ.tensor (sym K q b)) (LinearEquiv.refl K _) (fun x v => rfl),
    ← ((Equivalent.refl ρ).tensor hq₀).mult_eq, mult_of_equiv f hf.map_op] at h2
  exact (mult_sigma_le_one hX (isOrder_evenOdd q) hs).2 (by rw [h2]; exact one_ne_zero)

/-- **The existence half of the Pieri rule for contravariant types**, for a representation `σ` of the contravariant type
of one row of `b` cells. -/
theorem IsContravariant.mem_of_tensor_row {J J' : Type*} {ρ : GlRep K q J} {σ : GlRep K q J'} {r s : YoungDiagram}
    (hρ : ρ.IsContravariant r) {b : ℕ} (hσ : σ.IsContravariant (rowDiagram b)) {T : Finset YoungDiagram}
    (hT : (ρ.tensor σ).IsSumContravariant fun s : T => (s : YoungDiagram)) (hrs : IsHorizontalStrip r s)
    (hb : s.card = r.card + b) (hs : InHook q s) : s ∈ T := by
  -- the twist by the supertranspose gives covariant types
  have h1 : (ρ.twist.tensor σ.twist).IsSumCovariant fun s : T => (s : YoungDiagram) :=
    (isSumContravariant_iff.mp hT).of_equivalent
      ⟨LinearEquiv.refl K _, (twist_tensor ρ σ).symm (f := LinearEquiv.refl K _)⟩
  exact (isContravariant_iff.mp hρ).mem_of_tensor_row (isContravariant_iff.mp hσ) h1 hrs hb hs

/-- **The existence half of the Pieri rule for contravariant types.** Let `ρ` have the contravariant type `r`, and let
`s/r` be a horizontal strip with `b` cells, `s` in the hook. Then `s` is one of the types of every decomposition of
`ρ ⊗ Sym^b(V'^*)`. -/
theorem IsContravariant.mem_of_tensor_sym {J : Type*} {ρ : GlRep K q J} {r s : YoungDiagram}
    (hρ : ρ.IsContravariant r) {b : ℕ} {T : Finset YoungDiagram}
    (hT : (ρ.tensor (sym K q b).twist).IsSumContravariant fun s : T => (s : YoungDiagram))
    (hrs : IsHorizontalStrip r s) (hb : s.card = r.card + b) (hs : InHook q s) : s ∈ T := by
  -- the strip has `b` cells in different columns, so the first row of `s` has at least `b` cells
  have hb0 : b ≤ s.rowLen 0 := by
    have := IsHorizontalStrip.card_le_add hrs
    omega
  have hrow : rowDiagram b ≤ s := fun x hx => by
    obtain ⟨i, j⟩ := x
    obtain ⟨rfl, h1⟩ := mem_rowDiagram.mp hx
    exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  exact hρ.mem_of_tensor_row (isCovariant_iff.mp (isCovariant_sym (InHook.of_le hs hrow))) hT hrs hb hs

end Theorem

end GlRep

end VertexAlgebraTools
