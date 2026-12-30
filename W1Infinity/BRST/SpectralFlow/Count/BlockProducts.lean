module

public import W1Infinity.BRST.SpectralFlow.Count.SourceSteps
public import VertexAlgebraTools.Representations.PieriExistence

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# The multiplication by the letters of a block

Let `F` be the algebra of the letters `t_s₍ₘ₎`, `x_a₍ₘ₎`, `y_a₍ₘ₎` (`LineFree`), and let a block consist of the letters
`γ i₍ₘ₀₎`, `i ∈ R`, of one mode `m₀ < 0`. The polynomials of degree `b` in the variables `e_i`, `i ∈ R`, form the
symmetric power `S_b`. This file contains the linear map `S_b ⊗ F → F` that replaces the variables by the letters of the
block and multiplies: `u ⊗ f ↦ u(B) f`, where `B_i` is the multiplication by `γ i₍ₘ₀₎`. It is inverse to the separation
of the block (`separation`, `IsSeparation`), on the polynomials in the other letters. The field has characteristic zero.

* `derivation_mul_evalOp`: **a derivation and the value of a polynomial at supercommuting operators.** If an operator
  `D` satisfies `D B_i = (-1)^(π|i|) B_i D + ∑_j A_ij B_j`, and the operator `T` on the polynomials annihilates `1` and
  satisfies the same relation with the multiplications by the variables, then `D u(B) = u'(B) D + (T u)(B)`, where `u'`
  is the image of `u` under the sign operator for `π`.
* `blockMul r γ m₀ b`: the linear map `u ⊗ f ↦ u(B) f` for the polynomials `u` of degree `b`, where `B_i` is the
  multiplication by the letter `γ i₍ₘ₀₎`.
* `blockMul_lineOp`, `blockMul_modeEnergy`: it commutes with `𝔤𝔩(M|L)`, where `S_b` carries the representation of the
  variables, and with the operators of the weights, where the monomials have the sums of the weights of their letters.
* `blockMul_mem`: it maps `S_b ⊗ F'` to the polynomials in the letters of `P`, if `F'` consists of the polynomials in
  letters of `P` and if the letters of the block belong to `P`.
* `eq_zero_of_blockMul`: **it is injective on `S_b ⊗ F'`**, if the letters `γ i` are pairwise different and if `F'`
  consists of the polynomials in letters that do not belong to the block.
* `unstepMap M`: for a linear map `M : S ⊗ F → F` the linear map `(u ⊗ s) ⊗ f ↦ u ⊗ M(s ⊗ f)` from `(τ ⊗ S) ⊗ F` to
  `τ ⊗ F`, the inverse of `stepMap`, with the corresponding properties (`unstepMap_lineOp`, `unstepMap_modeEnergy`,
  `unstepMap_mem`, `eq_zero_of_unstepMap`).

*Proofs.* The relations for `u(B)` follow by induction over the polynomials (`symAll_induction`), as for
`op_mul_evalOp`. For the injectivity: the separation `Δ` of the block maps a polynomial `f` in the other letters to
`1 ⊗ f`, and `u(B) v` to `(u · ) Δ(v)`, so `Δ(u(B) f) = u ⊗ f`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

/-! ### Derivations and polynomials in operators -/

end W1Infinity.BRST

namespace VertexAlgebraTools.GlRep

open W1Infinity W1Infinity.BRST LinearOPE VertexSuperAlgebra

open scoped TensorProduct

section Evaluation

variable {K : Type*} [Field K] [CharZero K] {R : Type*} [Fintype R] [DecidableEq R] {q : R → Parity}

/-- The monomial `1` is even. -/
theorem symAll_par_symOne : (symAll K q).par (symOne q) = .even := by
  change (sym K q (symOne q).1).par (symOne q).2 = .even
  rw [sym_par]
  simp [weightParity, sym_wt, symOne]

/-- The sign operators do not change the polynomial `1`. -/
theorem symAll_signOp_one (s : Parity) :
    (symAll K q).signOp s (Finsupp.single (symOne q) 1) = Finsupp.single (symOne q) 1 := by
  rw [signOp_single, symAll_par_symOne, Parity.koszulSign_even_right, mul_one]

variable {V : Type*} [AddCommGroup V] [Module K V] {B : R → Module.End K V}
  (hB : ∀ r r' v, B r (B r' v) = Parity.koszulSign K (q r) (q r') • B r' (B r v))
include hB

/-- **A derivation and the value of a polynomial at supercommuting operators.** Let the operator `D` satisfy
`D B_r = (-1)^(π|r|) B_r D + ∑_j A_rj B_j`, and let the operator `T` on the polynomials annihilate `1` and satisfy the
same relation with the multiplications by the variables. Then `D u(B) = u'(B) D + (T u)(B)` for every polynomial `u`,
where `u'` is the image of `u` under the sign operator for `π`. -/
theorem derivation_mul_evalOp {T : Module.End K ((Σ b, SymIndex q b) →₀ K)} {D : Module.End K V} {π : Parity}
    {A : R → R →₀ K} (hT0 : T (Finsupp.single (symOne q) 1) = 0)
    (hT : ∀ r u, T (mulAll K q r u) = Parity.koszulSign K π (q r) • mulAll K q r (T u) +
      Finsupp.linearCombination K (fun j => mulAll K q j u) (A r))
    (hD : ∀ r v, D (B r v) = Parity.koszulSign K π (q r) • B r (D v) +
      Finsupp.linearCombination K (fun j => B j v) (A r))
    (u : (Σ b, SymIndex q b) →₀ K) :
    D * evalOp q B u = evalOp q B ((symAll K q).signOp π u) * D + evalOp q B (T u) := by
  let S : Submodule K ((Σ b, SymIndex q b) →₀ K) :=
    { carrier := {u | D * evalOp q B u = evalOp q B ((symAll K q).signOp π u) * D + evalOp q B (T u)}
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
    change D * evalOp q B _ = evalOp q B ((symAll K q).signOp π _) * D + evalOp q B (T _)
    rw [hT0, map_zero, add_zero, symAll_signOp_one, evalOp_one, mul_one, one_mul]
  · -- the product with a variable
    change D * evalOp q B (mulAll K q r u) = evalOp q B ((symAll K q).signOp π (mulAll K q r u)) * D +
      evalOp q B (T (mulAll K q r u))
    change D * evalOp q B u = _ at hu
    have hDB : D * B r = Parity.koszulSign K π (q r) • (B r * D) + Finsupp.linearCombination K B (A r) :=
      LinearMap.ext fun v => by
        rw [mul_apply_eq_comp, hD, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp]
        exact congrArg (_ + ·) (LinearMap.map_finsupp_linearCombination (LinearMap.applyₗ (R := K) v) (A r)).symm
    have h1 : evalOp q B (Finsupp.linearCombination K (fun j => mulAll K q j u) (A r)) =
        Finsupp.linearCombination K B (A r) * evalOp q B u := by
      rw [LinearMap.map_finsupp_linearCombination, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_mul]
      refine Finsupp.sum_congr fun j _ => ?_
      rw [Function.comp_apply, evalOp_mulAll hB, smul_mul_assoc]
    rw [symAll_signOp_mulAll, hT, map_smul, map_add, map_smul, h1]
    simp only [evalOp_mulAll hB]
    rw [← mul_assoc, hDB, add_mul, smul_mul_assoc, mul_assoc, hu]
    simp only [mul_add, smul_add, smul_mul_assoc, mul_assoc, add_assoc]

end Evaluation

end VertexAlgebraTools.GlRep

namespace W1Infinity.BRST

open VertexAlgebraTools GlRep LinearOPE VertexSuperAlgebra

open scoped TensorProduct

/-! ### The multiplication by the letters of a block -/

section Block

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity}
  {R : Type*} [Fintype R] [DecidableEq R] {r : R → Parity} (γ : R → Fin n ⊕ (I ⊕ I)) (m₀ : ℤ)

omit [Algebra ℚ K] [CharZero K] [DecidableEq I] [Fintype R] [DecidableEq R] in
/-- With more letters there are more polynomials. -/
theorem letterSpan_mono {P Q : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)} (h : P ⊆ Q) :
    letterSpan (commOPE K (linePar n p)) P ≤ letterSpan (commOPE K (linePar n p)) Q :=
  Submodule.span_mono fun _ ⟨l, hl, hv⟩ => ⟨l, fun x hx => h (hl x hx), hv⟩

variable (r) in
/-- **The multiplication by the letters of a block**: the linear map `S_b ⊗ F → F`, `u ⊗ f ↦ u(B) f`, where `u` is a
polynomial of degree `b` in the variables of the block and `B_i` is the multiplication by the letter `γ i₍ₘ₀₎`. -/
def blockMul (b : ℕ) : (SymIndex r b →₀ K) ⊗[K] LineFree K n p →ₗ[K] LineFree K n p :=
  TensorProduct.lift (evalOp r (fun i => Voa.op (commOPE K (linePar n p)) (γ i) m₀) ∘ₗ
    sigmaIncl K (fun b => SymIndex r b) b)

omit [CharZero K] [DecidableEq I] [DecidableEq R] in
/-- The value on a pure tensor. -/
theorem blockMul_tmul (b : ℕ) (u : SymIndex r b →₀ K) (f : LineFree K n p) :
    blockMul r γ m₀ b (u ⊗ₜ f) =
      evalOp r (fun i => Voa.op (commOPE K (linePar n p)) (γ i) m₀) (sigmaIncl K (fun b => SymIndex r b) b u) f :=
  rfl

variable {γ} (hr : ∀ i, linePar n p (γ i) = r i)
include hr

omit [CharZero K] [DecidableEq I] [Fintype R] [DecidableEq R] in
/-- The letters of the block supercommute with the signs of their parities. -/
theorem blockOps_comm (i j : R) (v : LineFree K n p) :
    Voa.op (commOPE K (linePar n p)) (γ i) m₀ (Voa.op _ (γ j) m₀ v) =
      Parity.koszulSign K (r i) (r j) • Voa.op _ (γ j) m₀ (Voa.op _ (γ i) m₀ v) := by
  rw [← hr, ← hr]
  exact comm_op_op _ _ _ _ v

/-- **The multiplication commutes with `𝔤𝔩(M|L)`.** Let `T` be a representation on the polynomials in the variables of
the block, with the parities of the symmetric algebra, that annihilates `1` and acts on the product of a variable and
a polynomial as the matrix units act on the letters of the block (`hT1`, `hA`). Let `S` be a representation on the
polynomials of degree `b` for which the inclusion into all polynomials is a homomorphism. Then the multiplication maps
`E_x` on `S ⊗ F` to `E_x` on `F`. -/
theorem blockMul_lineOp {T : GlRep K p (Σ b, SymIndex r b)} (hT : T.par = (symAll K r).par) {b : ℕ}
    {S : GlRep K p (SymIndex r b)} (hS : S.IsHom T (sigmaIncl K (fun b => SymIndex r b) b))
    (hT0 : ∀ x, T.op x (Finsupp.single (symOne r) 1) = 0) {A : I × I → R → R →₀ K}
    (hT1 : ∀ x i u, T.op x (mulAll K r i u) = Parity.koszulSign K (p x.1 + p x.2) (r i) •
      mulAll K r i (T.op x u) + Finsupp.linearCombination K (fun j => mulAll K r j u) (A x i))
    (hA : ∀ x i, lineAct K n p x (γ i) = (A x i).mapDomain γ) (x : I × I)
    (z : (SymIndex r b →₀ K) ⊗[K] LineFree K n p) :
    blockMul r γ m₀ b (lineOp n S x z) = lineDer K n p x (blockMul r γ m₀ b z) := by
  have hs : ∀ s u, T.signOp s u = (symAll K r).signOp s u := fun s u => by
    unfold signOp
    rw [hT]
  -- the matrix units act on the letters of the block as on the variables
  have hD : ∀ i v, lineDer K n p x (Voa.op (commOPE K (linePar n p)) (γ i) m₀ v) =
      Parity.koszulSign K (p x.1 + p x.2) (r i) • Voa.op _ (γ i) m₀ (lineDer K n p x v) +
        Finsupp.linearCombination K (fun j => Voa.op (commOPE K (linePar n p)) (γ j) m₀ v) (A x i) := fun i v => by
    rw [lineDer_op, hr, hA, Finsupp.linearCombination_mapDomain]
    rfl
  induction z using TensorProduct.inductionOn with
  | add z z' h h' => simp only [map_add, h, h']
  | tmul u f =>
    have h1 := LinearMap.congr_fun (derivation_mul_evalOp (blockOps_comm m₀ hr) (D := lineDer K n p x)
      (π := p x.1 + p x.2) (T := T.op x) (A := A x) (hT0 x) (hT1 x) hD (sigmaIncl K _ b u)) f
    rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp] at h1
    rw [lineOp_tmul, map_add, blockMul_tmul, blockMul_tmul, blockMul_tmul, hS.map_op, hS.map_signOp, hs, add_comm,
      h1]

omit hr [Algebra ℚ K] [CharZero K] [DecidableEq R] in
/-- The inclusion of the polynomials of degree `b` into all polynomials preserves the weights, if the weight of a
monomial is the sum of the weights `κ i` of its variables. -/
theorem sigmaIncl_wtOp (κ : R → ℤ) (b : ℕ) (u : SymIndex r b →₀ K) :
    sigmaIncl K (fun b => SymIndex r b) b (wtOp K (fun s : SymIndex r b => ∑ i, (s.1 i : ℤ) * κ i) u) =
      wtOp K (fun s : Σ b, SymIndex r b => ∑ i, (s.2.1 i : ℤ) * κ i) (sigmaIncl K (fun b => SymIndex r b) b u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single s c =>
    rw [wtOp, Finsupp.linearCombination_single, sigmaIncl_single, Finsupp.smul_single, sigmaIncl_single, wtOp,
      Finsupp.linearCombination_single, Finsupp.smul_single]

omit [DecidableEq I] in
/-- **The multiplication preserves the weights**: the monomials of the variables of the block have the sums of the
weights `δ (γ i) m₀` of their letters. -/
theorem blockMul_modeEnergy (δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ) {b : ℕ} (z : (SymIndex r b →₀ K) ⊗[K] LineFree K n p) :
    blockMul r γ m₀ b (modeEnergy n p δ (fun s => ∑ i, (s.1 i : ℤ) * δ (γ i) m₀) z) =
      degOp (commOPE_isDegree δ) (blockMul r γ m₀ b z) := by
  have hT0 : wtOp K (fun s : Σ b, SymIndex r b => ∑ i, (s.2.1 i : ℤ) * δ (γ i) m₀) (Finsupp.single (symOne r) 1) =
      0 := by
    rw [wtOp, Finsupp.linearCombination_single, one_smul]
    have h1 : ∑ i, (((symOne r).2.1 i : ℕ) : ℤ) * δ (γ i) m₀ = 0 := Finset.sum_eq_zero fun i _ => by
      change ((0 : ℕ) : ℤ) * δ (γ i) m₀ = 0
      simp
    rw [h1, Int.cast_zero, Finsupp.single_zero]
  -- the weight is a derivation that multiplies the letter of the variable `i` by its weight
  have key := fun u => derivation_mul_evalOp (blockOps_comm m₀ hr) (D := degOp (commOPE_isDegree δ)) (π := .even)
    (T := wtOp K fun s : Σ b, SymIndex r b => ∑ i, (s.2.1 i : ℤ) * δ (γ i) m₀)
    (A := fun i => Finsupp.single i ((δ (γ i) m₀ : ℤ) : K)) hT0 (fun i u => by
      rw [Parity.koszulSign_even_left, one_smul, Finsupp.linearCombination_single, wtOp_mulAll])
    (fun i v => by
      rw [Parity.koszulSign_even_left, one_smul, Finsupp.linearCombination_single, degOp_op, add_comm]) u
  induction z using TensorProduct.inductionOn with
  | add z z' h h' => simp only [map_add, h, h']
  | tmul u f =>
    have h1 := LinearMap.congr_fun (key (sigmaIncl K _ b u)) f
    rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, (symAll K r).signOp_even] at h1
    rw [modeEnergy_tmul, map_add, blockMul_tmul, blockMul_tmul, blockMul_tmul, sigmaIncl_wtOp, add_comm, h1]

omit [DecidableEq I] in
/-- The values of a polynomial at the letters of the block preserve the polynomials in the letters of `P`, if the
letters of the block belong to `P`. -/
theorem evalOp_mem {P : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)} (hP : ∀ i, (γ i, m₀) ∈ P) (u : (Σ b, SymIndex r b) →₀ K)
    {f : LineFree K n p} (hf : f ∈ letterSpan (commOPE K (linePar n p)) P) :
    evalOp r (fun i => Voa.op (commOPE K (linePar n p)) (γ i) m₀) u f ∈ letterSpan (commOPE K (linePar n p)) P := by
  let S : Submodule K ((Σ b, SymIndex r b) →₀ K) :=
    { carrier := {u | ∀ f ∈ letterSpan (commOPE K (linePar n p)) P,
        evalOp r (fun i => Voa.op (commOPE K (linePar n p)) (γ i) m₀) u f ∈ letterSpan (commOPE K (linePar n p)) P}
      add_mem' := fun {u v} hu hv f hf => by
        rw [map_add, LinearMap.add_apply]
        exact add_mem (hu f hf) (hv f hf)
      zero_mem' := fun f _ => by
        rw [map_zero, LinearMap.zero_apply]
        exact zero_mem _
      smul_mem' := fun a u hu f hf => by
        rw [map_smul, LinearMap.smul_apply]
        exact Submodule.smul_mem _ a (hu f hf) }
  have h1 : u ∈ S := symAll_induction (S := S) (fun f hf => by
      change evalOp r _ (Finsupp.single (symOne r) 1) f ∈ _
      rw [evalOp_one]
      exact hf)
    (fun i u hu f hf => by
      change evalOp r _ (mulAll K r i u) f ∈ _
      rw [evalOp_mulAll (blockOps_comm m₀ hr), mul_apply_eq_comp]
      exact op_mem_letterSpan (hP i) (hu f hf)) u
  exact h1 f hf

omit [DecidableEq I] in
/-- **The values of the multiplication are polynomials in the letters of `P`**, if the second factor consists of
polynomials in letters of `P` and the letters of the block belong to `P`. -/
theorem blockMul_mem {P Q : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)} (hQP : Q ⊆ P) (hP : ∀ i, (γ i, m₀) ∈ P) {b : ℕ}
    {z : (SymIndex r b →₀ K) ⊗[K] LineFree K n p}
    (hz : z ∈ tensorIn (SymIndex r b →₀ K) (letterSpan (commOPE K (linePar n p)) Q)) :
    blockMul r γ m₀ b z ∈ letterSpan (commOPE K (linePar n p)) P := by
  refine tensorIn_le (S := (letterSpan (commOPE K (linePar n p)) P).comap (blockMul r γ m₀ b))
    (fun u f hf => ?_) hz
  rw [Submodule.mem_comap, blockMul_tmul]
  exact evalOp_mem m₀ hr hP _ (letterSpan_mono hQP hf)

omit [DecidableEq I] in
/-- **The multiplication is injective on `S_b ⊗ F'`**, if the letters `γ i`, `i ∈ R`, are pairwise different. Here `F'`
consists of the polynomials in letters that do not belong to the block. -/
theorem eq_zero_of_blockMul (hγ : Function.Injective γ) (hm₀ : m₀ < 0) {Q : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)}
    (hQ : ∀ x ∈ Q, x.2 < 0 ∧ (x.2 = m₀ → x.1 ∉ Set.range γ)) {b : ℕ}
    {z : (SymIndex r b →₀ K) ⊗[K] LineFree K n p}
    (hz : z ∈ tensorIn (SymIndex r b →₀ K) (letterSpan (commOPE K (linePar n p)) Q))
    (h : blockMul r γ m₀ b z = 0) : z = 0 := by
  -- the separation of the block
  let c : Fin n ⊕ (I ⊕ I) → Option R := Function.partialInv γ
  have hc : ∀ a i, c a = some i ↔ a = γ i := fun a i => (hγ.isPartialInv i a).trans eq_comm
  have hc0 : ∀ a, c a = none ↔ a ∉ Set.range γ := fun a => by
    rw [Option.eq_none_iff_forall_ne_some]
    exact ⟨fun h ⟨i, hi⟩ => h i ((hc a i).mpr hi.symm), fun h i hi => h ⟨i, ((hc a i).mp hi).symm⟩⟩
  have hcr : ∀ a i, c a = some i → linePar n p a = r i := fun a i h => by rw [(hc a i).mp h, hr]
  -- the separation maps a polynomial `f` in the other letters to `1 ⊗ f`
  have h1 : ∀ f ∈ letterSpan (commOPE K (linePar n p)) Q,
      separation K m₀ hcr f = Finsupp.single (symOne r) 1 ⊗ₜ f := by
    intro f hf
    refine (Submodule.span_le (p := LinearMap.eqLocus (separation K m₀ hcr)
      (TensorProduct.mk K _ (LineFree K n p) (Finsupp.single (symOne r) 1)))).mpr ?_ hf
    rintro _ ⟨l, hl, rfl⟩
    induction l with
    | nil => exact separation_vac hcr
    | cons x l ih =>
      obtain ⟨h2, h3⟩ := List.forall_mem_cons.mp hl
      have h4 : blockVar c m₀ x.1 x.2 = none := blockVar_eq_none.mpr fun e => (hc0 _).mpr ((hQ x h2).2 e)
      have ih' : separation K m₀ hcr (Voa.word _ l) = Finsupp.single (symOne r) 1 ⊗ₜ Voa.word _ l := ih h3
      change separation K m₀ hcr (Voa.op _ x.1 x.2 (Voa.word _ l)) = _
      rw [separation_op hcr x.1 (hQ x h2).1, blockOp_none h4, ih', TensorProduct.map_tmul, symAll_signOp_one]
      rfl
  -- the separation of `u(B) v` is `u` times the separation of `v`
  have h2 : ∀ u v, separation K m₀ hcr (evalOp r (fun i => Voa.op (commOPE K (linePar n p)) (γ i) m₀) u v) =
      TensorProduct.map (evalOp r (mulAll K r) u) LinearMap.id (separation K m₀ hcr v) := by
    intro u
    let S : Submodule K ((Σ b, SymIndex r b) →₀ K) :=
      { carrier := {u | ∀ v, separation K m₀ hcr (evalOp r (fun i => Voa.op (commOPE K (linePar n p)) (γ i) m₀) u v) =
          TensorProduct.map (evalOp r (mulAll K r) u) LinearMap.id (separation K m₀ hcr v)}
        add_mem' := fun {u u'} hu hu' v => by
          rw [map_add, LinearMap.add_apply, map_add, hu, hu', map_add, TensorProduct.map_add_left,
            LinearMap.add_apply]
        zero_mem' := fun v => by
          rw [map_zero, LinearMap.zero_apply, map_zero, map_zero, TensorProduct.map_zero_left, LinearMap.zero_apply]
        smul_mem' := fun a u hu v => by
          rw [map_smul, LinearMap.smul_apply, map_smul, hu, map_smul, TensorProduct.map_smul_left,
            LinearMap.smul_apply] }
    refine symAll_induction (S := S) (fun v => ?_) (fun i u hu v => ?_) u
    · change separation K m₀ hcr (evalOp r _ _ v) = TensorProduct.map (evalOp r (mulAll K r) _) LinearMap.id _
      rw [evalOp_one, evalOp_one, one_apply_eq_self, Module.End.one_eq_id, TensorProduct.map_id, LinearMap.id_apply]
    · change separation K m₀ hcr (evalOp r _ (mulAll K r i u) v) =
        TensorProduct.map (evalOp r (mulAll K r) (mulAll K r i u)) LinearMap.id _
      have hi : blockVar c m₀ (γ i) m₀ = some i := blockVar_eq_some.mpr ⟨rfl, (hc _ i).mpr rfl⟩
      have h3 : TensorProduct.map (mulAll K r i * evalOp r (mulAll K r) u) (LinearMap.id : LineFree K n p →ₗ[K] _) =
          TensorProduct.map (mulAll K r i) LinearMap.id ∘ₗ
            TensorProduct.map (evalOp r (mulAll K r) u) LinearMap.id := by
        rw [Module.End.mul_eq_comp, ← TensorProduct.map_comp, LinearMap.id_comp]
      rw [evalOp_mulAll (blockOps_comm m₀ hr), mul_apply_eq_comp, separation_op hcr (γ i) hm₀, hu v, blockOp_some hi,
        evalOp_mulAll (mulAll_mulAll K r), h3, LinearMap.comp_apply]
  -- the value of `u` at the multiplications, applied to `1`, is `u`
  have h3 : ∀ u, evalOp r (mulAll K r) u (Finsupp.single (symOne r) 1) = u := by
    intro u
    let S : Submodule K ((Σ b, SymIndex r b) →₀ K) :=
      { carrier := {u | evalOp r (mulAll K r) u (Finsupp.single (symOne r) 1) = u}
        add_mem' := fun {u u'} hu hu' => by
          change evalOp r _ (u + u') _ = u + u'
          change evalOp r _ u _ = u at hu
          change evalOp r _ u' _ = u' at hu'
          rw [map_add, LinearMap.add_apply, hu, hu']
        zero_mem' := by
          change evalOp r _ 0 _ = 0
          rw [map_zero, LinearMap.zero_apply]
        smul_mem' := fun a u hu => by
          change evalOp r _ (a • u) _ = a • u
          change evalOp r _ u _ = u at hu
          rw [map_smul, LinearMap.smul_apply, hu] }
    refine symAll_induction (S := S) ?_ (fun i u hu => ?_) u
    · change evalOp r _ _ _ = _
      rw [evalOp_one, one_apply_eq_self]
    · change evalOp r _ (mulAll K r i u) _ = mulAll K r i u
      change evalOp r _ u _ = u at hu
      rw [evalOp_mulAll (mulAll_mulAll K r), mul_apply_eq_comp, hu]
  -- so the separation of the value is `z`, as a polynomial of the symmetric algebra
  have h4 : separation K m₀ hcr (blockMul r γ m₀ b z) =
      TensorProduct.map (sigmaIncl K (fun b => SymIndex r b) b) LinearMap.id z := by
    refine tensorIn_le (S := LinearMap.eqLocus (separation K m₀ hcr ∘ₗ blockMul r γ m₀ b)
      (TensorProduct.map (sigmaIncl K (fun b => SymIndex r b) b) LinearMap.id)) (fun u f hf => ?_) hz
    rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, blockMul_tmul, h2, h1 f hf, TensorProduct.map_tmul, h3,
      TensorProduct.map_tmul, LinearMap.id_apply]
  rw [h, map_zero] at h4
  have h5 := congrArg (TensorProduct.map (sigmaProj K (fun b => SymIndex r b) b) LinearMap.id) h4
  rw [map_zero, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp] at h5
  have h6 : sigmaProj K (fun b => SymIndex r b) b ∘ₗ sigmaIncl K (fun b => SymIndex r b) b = LinearMap.id :=
    LinearMap.ext (sigmaProj_sigmaIncl b)
  rw [h6, TensorProduct.map_id, LinearMap.id_apply] at h5
  exact h5.symm

end Block

/-! ### From the first factor back to the letters -/

section Unstep

variable {K : Type*} [Field K] {J B F F' : Type*} [AddCommGroup F] [Module K F] [AddCommGroup F'] [Module K F']

variable (K J B F) in
/-- The linear isomorphism `(u ⊗ t) ⊗ f ↦ u ⊗ (t ⊗ f)`, the inverse of `assocPair`. -/
def unassocPair : (((J × B) →₀ K) ⊗[K] F) ≃ₗ[K] (J →₀ K) ⊗[K] ((B →₀ K) ⊗[K] F) :=
  (TensorProduct.congr (finsuppTensorFinsupp' K J B).symm (LinearEquiv.refl K F)).trans
    (TensorProduct.assoc K (J →₀ K) (B →₀ K) F)

/-- The value on a pure tensor. -/
theorem unassocPair_pair (u : J →₀ K) (t : B →₀ K) (f : F) :
    unassocPair K J B F (coordTensor u t ⊗ₜ f) = u ⊗ₜ (t ⊗ₜ f) := by
  simp only [unassocPair, coordTensor, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply,
    LinearEquiv.refl_apply, TensorProduct.assoc_tmul]

/-- **Induction over `(V ⊗ S) ⊗ F`**: a property that holds for `0`, for sums and for the vectors `(u ⊗ t) ⊗ f` holds
for all vectors. -/
theorem pair_tensor_induction {P : ((J × B) →₀ K) ⊗[K] F → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (h : ∀ u t f, P (coordTensor u t ⊗ₜ f)) (z : ((J × B) →₀ K) ⊗[K] F) : P z := by
  induction z using TensorProduct.inductionOn with
  | tmul w f =>
    induction w using Finsupp.induction_linear with
    | zero => rw [TensorProduct.zero_tmul]; exact h0
    | add v w hv hw => rw [TensorProduct.add_tmul]; exact hadd _ _ hv hw
    | single x c =>
      have h1 : Finsupp.single x c = coordTensor (Finsupp.single x.1 c) (Finsupp.single x.2 (1 : K)) := by
        rw [coordTensor_single, mul_one]
      rw [h1]
      exact h _ _ _
  | add x y hx hy => exact hadd _ _ hx hy

/-- **The map back from `(V ⊗ S) ⊗ F` to `V ⊗ F'`** for a linear map `M : S ⊗ F → F'`: `(u ⊗ t) ⊗ f ↦ u ⊗ M(t ⊗ f)`.
For the multiplication by the letters of a block it is the inverse of `stepMap`. -/
def unstepMap (M : (B →₀ K) ⊗[K] F →ₗ[K] F') : ((J × B) →₀ K) ⊗[K] F →ₗ[K] (J →₀ K) ⊗[K] F' :=
  M.lTensor (J →₀ K) ∘ₗ (unassocPair K J B F).toLinearMap

/-- The value on a pure tensor. -/
theorem unstepMap_pair (M : (B →₀ K) ⊗[K] F →ₗ[K] F') (u : J →₀ K) (t : B →₀ K) (f : F) :
    unstepMap M (coordTensor u t ⊗ₜ f) = u ⊗ₜ M (t ⊗ₜ f) := by
  rw [unstepMap, LinearMap.comp_apply, LinearEquiv.coe_coe, unassocPair_pair, LinearMap.lTensor_tmul]

/-- The components of the image of `M ⊗ 1`. -/
private theorem tensorCoord_lTensor (M : (B →₀ K) ⊗[K] F →ₗ[K] F') (j : J)
    (y : (J →₀ K) ⊗[K] ((B →₀ K) ⊗[K] F)) : tensorCoord j (M.lTensor (J →₀ K) y) = M (tensorCoord j y) := by
  induction y using TensorProduct.inductionOn with
  | tmul u g => rw [LinearMap.lTensor_tmul, tensorCoord_tmul, tensorCoord_tmul, map_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- If `M` maps `S ⊗ Q` to `Q'`, then the map back maps `(V ⊗ S) ⊗ Q` to `V ⊗ Q'`. -/
theorem unstepMap_mem {M : (B →₀ K) ⊗[K] F →ₗ[K] F'} {Q : Submodule K F} {Q' : Submodule K F'}
    (hM : ∀ y ∈ tensorIn (B →₀ K) Q, M y ∈ Q') {z : ((J × B) →₀ K) ⊗[K] F} (hz : z ∈ tensorIn ((J × B) →₀ K) Q) :
    unstepMap M z ∈ tensorIn (J →₀ K) Q' := by
  refine tensorIn_le (S := (tensorIn (J →₀ K) Q').comap (unstepMap M)) (fun w f hf => ?_) hz
  induction w using Finsupp.induction_linear with
  | zero => rw [TensorProduct.zero_tmul, Submodule.mem_comap, map_zero]; exact zero_mem _
  | add v w hv hw => rw [TensorProduct.add_tmul]; exact add_mem hv hw
  | single x c =>
    have h1 : Finsupp.single x c = coordTensor (Finsupp.single x.1 c) (Finsupp.single x.2 (1 : K)) := by
      rw [coordTensor_single, mul_one]
    rw [h1, Submodule.mem_comap, unstepMap_pair]
    exact tmul_mem_tensorIn _ (hM _ (tmul_mem_tensorIn _ hf))

/-- **The map back is injective on `(V ⊗ S) ⊗ Q`**, if `M` is injective on `S ⊗ Q`. -/
theorem eq_zero_of_unstepMap {M : (B →₀ K) ⊗[K] F →ₗ[K] F'} {Q : Submodule K F}
    (hM : ∀ y ∈ tensorIn (B →₀ K) Q, M y = 0 → y = 0) {z : ((J × B) →₀ K) ⊗[K] F}
    (hz : z ∈ tensorIn ((J × B) →₀ K) Q) (h : unstepMap M z = 0) : z = 0 := by
  -- the components of `u ⊗ (t ⊗ f)` belong to `S ⊗ Q`
  have h1 : unassocPair K J B F z ∈ tensorIn (J →₀ K) (tensorIn (B →₀ K) Q) := by
    refine tensorIn_le (S := (tensorIn (J →₀ K) (tensorIn (B →₀ K) Q)).comap (unassocPair K J B F).toLinearMap)
      (fun w f hf => ?_) hz
    induction w using Finsupp.induction_linear with
    | zero => rw [TensorProduct.zero_tmul, Submodule.mem_comap, map_zero]; exact zero_mem _
    | add v w hv hw => rw [TensorProduct.add_tmul]; exact add_mem hv hw
    | single x c =>
      have h2 : Finsupp.single x c = coordTensor (Finsupp.single x.1 c) (Finsupp.single x.2 (1 : K)) := by
        rw [coordTensor_single, mul_one]
      rw [h2, Submodule.mem_comap, LinearEquiv.coe_coe, unassocPair_pair]
      exact tmul_mem_tensorIn _ (tmul_mem_tensorIn _ hf)
  have h3 : unassocPair K J B F z = 0 := eq_zero_of_tensorCoord fun j => by
    have h4 := LinearMap.congr_arg (f := tensorCoord j) h
    rw [unstepMap, LinearMap.comp_apply, tensorCoord_lTensor, map_zero] at h4
    exact hM _ (mem_tensorIn_iff.mp h1 j) h4
  exact (unassocPair K J B F).map_eq_zero_iff.mp h3

end Unstep

section UnstepLine

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity} {J B : Type*}
  {M : (B →₀ K) ⊗[K] LineFree K n p →ₗ[K] LineFree K n p}

/-- **The map back commutes with `𝔤𝔩(M|L)`**, if `M` maps the action on `S ⊗ F` to the action on `F`. -/
theorem unstepMap_lineOp (τ : GlRep K p J) {X : GlRep K p B} {x : I × I}
    (hM : ∀ y, M (lineOp n X x y) = lineDer K n p x (M y)) (z : ((J × B) →₀ K) ⊗[K] LineFree K n p) :
    unstepMap M (lineOp n (τ.tensor X) x z) = lineOp n τ x (unstepMap M z) := by
  refine pair_tensor_induction (P := fun z => unstepMap M (lineOp n (τ.tensor X) x z) = lineOp n τ x (unstepMap M z))
    (by simp only [map_zero]) (fun y z hy hz => by simp only [map_add, hy, hz]) (fun u t f => ?_) z
  have h1 := hM (t ⊗ₜ f)
  rw [lineOp_tmul] at h1
  rw [lineOp_tmul, tensor_op, tensor_signOp, TensorProduct.add_tmul, map_add, map_add, unstepMap_pair, unstepMap_pair,
    unstepMap_pair, unstepMap_pair, lineOp_tmul, add_assoc, ← TensorProduct.tmul_add, ← map_add, h1]

omit [DecidableEq I] in
/-- **The map back is compatible with the operators of the weights**, if `M` maps the weight on `S ⊗ F` to the weight
on `F`. The basis vector `j ⊗ s` of `V ⊗ S` has the weight `k j + k' s`. -/
theorem unstepMap_modeEnergy {δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ} {k : J → ℤ} {k' : B → ℤ}
    (hM : ∀ y, M (modeEnergy n p δ k' y) = degOp (commOPE_isDegree δ) (M y)) (z : ((J × B) →₀ K) ⊗[K] LineFree K n p) :
    unstepMap M (modeEnergy n p δ (fun x : J × B => k x.1 + k' x.2) z) = modeEnergy n p δ k (unstepMap M z) := by
  refine pair_tensor_induction (P := fun z => unstepMap M (modeEnergy n p δ (fun x : J × B => k x.1 + k' x.2) z) =
    modeEnergy n p δ k (unstepMap M z)) (by simp only [map_zero]) (fun y z hy hz => by simp only [map_add, hy, hz])
    (fun u t f => ?_) z
  have h1 : wtOp K (fun x : J × B => k x.1 + k' x.2) (coordTensor u t) = coordTensor (wtOp K k u) t +
    coordTensor u (wtOp K k' t) := by
    ext ⟨j, s⟩
    rw [wtOp_apply, coordTensor_apply, Finsupp.add_apply, coordTensor_apply, coordTensor_apply, wtOp_apply, wtOp_apply]
    push_cast
    ring
  have h2 := hM (t ⊗ₜ f)
  rw [modeEnergy_tmul] at h2
  rw [modeEnergy_tmul, h1, TensorProduct.add_tmul, map_add, map_add, unstepMap_pair, unstepMap_pair, unstepMap_pair,
    unstepMap_pair, modeEnergy_tmul, add_assoc, ← TensorProduct.tmul_add, ← map_add, h2]

end UnstepLine

/-! ### Equivariant maps that are not zero -/

section NonZero

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity}
  {R : Type*} [Fintype R] [DecidableEq R] {r : R → Parity} {γ : R → Fin n ⊕ (I ⊕ I)} {m₀ : ℤ} {J J' : Type*}
  {τ : GlRep K p J} {k : J → ℤ} {σ : GlRep K p J'} {δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ}
  {P Q : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)} {w : ℤ}

/-- **The multiplication by the letters of a block gives maps that are not zero.** Let the block consist of pairwise
different letters `γ i₍ₘ₀₎`, on which the matrix units act as on the variables in the representation `T` (as in
`exists_isSeparation`), and let `S` be the representation on the polynomials of degree `b`. Let the letters of `Q` have
negative modes, not belong to the block, and belong to `P`, and let the letters of the block belong to `P`. If there is
a nonzero equivariant map of the weight `w` to `(τ ⊗ S) ⊗ F` with letters in `Q`, where the monomials of `S` have the
sums of the weights of their letters, then there is one to `τ ⊗ F` with letters in `P`: the composition with
`(u ⊗ s) ⊗ f ↦ u ⊗ s(B) f`. -/
theorem weightMaps_ne_bot_of_blockMul (hr : ∀ i, linePar n p (γ i) = r i) (hγ : Function.Injective γ)
    (hm₀ : m₀ < 0) {T : GlRep K p (Σ b, SymIndex r b)} (hT : T.par = (symAll K r).par) {b : ℕ}
    {S : GlRep K p (SymIndex r b)} (hS : S.IsHom T (sigmaIncl K (fun b => SymIndex r b) b))
    (hT0 : ∀ x, T.op x (Finsupp.single (symOne r) 1) = 0) {A : I × I → R → R →₀ K}
    (hT1 : ∀ x i u, T.op x (mulAll K r i u) = Parity.koszulSign K (p x.1 + p x.2) (r i) •
      mulAll K r i (T.op x u) + Finsupp.linearCombination K (fun j => mulAll K r j u) (A x i))
    (hA : ∀ x i, lineAct K n p x (γ i) = (A x i).mapDomain γ)
    (hQ : ∀ x ∈ Q, x.2 < 0 ∧ (x.2 = m₀ → x.1 ∉ Set.range γ)) (hQP : Q ⊆ P) (hP : ∀ i, (γ i, m₀) ∈ P)
    (h : weightMaps (lineOp n (τ.tensor S)) (modeEnergy n p δ fun x => k x.1 + ∑ i, (x.2.1 i : ℤ) * δ (γ i) m₀)
      (tensorIn _ (letterSpan (commOPE K (linePar n p)) Q)) σ w ≠ ⊥) :
    weightMaps (lineOp n τ) (modeEnergy n p δ k) (tensorIn _ (letterSpan (commOPE K (linePar n p)) P)) σ w ≠ ⊥ := by
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).mp h
  refine (Submodule.ne_bot_iff _).mpr ⟨unstepMap (J := J) (blockMul r γ m₀ b) ∘ₗ f, ?_, fun h0 => hf0 ?_⟩
  · have h1 := comp_mem_weightMaps (g := unstepMap (J := J) (blockMul r γ m₀ b)) (c := 0) (O' := lineOp n τ)
      (E' := modeEnergy n p δ k) (P' := tensorIn _ (letterSpan (commOPE K (linePar n p)) P))
      (fun x t _ => unstepMap_lineOp τ (blockMul_lineOp m₀ hr hT hS hT0 hT1 hA x) t)
      (fun t _ => by
        rw [Int.cast_zero, zero_smul, add_zero]
        exact unstepMap_modeEnergy (blockMul_modeEnergy m₀ hr δ) t)
      (fun t ht => unstepMap_mem (fun y hy => blockMul_mem m₀ hr hQP hP hy) ht) hf
    rwa [sub_zero] at h1
  · refine LinearMap.ext fun u => eq_zero_of_unstepMap (fun y hy h2 => eq_zero_of_blockMul m₀ hr hγ hm₀ hQ hy h2)
      (hf.2.2 u) ?_
    exact LinearMap.congr_fun h0 u

/-- **The block of the letters `y_a₍ₘ₀₎`.** A nonzero equivariant map to `(τ ⊗ Sym^b(V)) ⊗ F` with letters in `Q` gives
a nonzero equivariant map of the same weight to `τ ⊗ F` with letters in `P`, if the letters of `Q` belong to `P` and are
not letters `y_a₍ₘ₀₎`, and if the letters `y_a₍ₘ₀₎` belong to `P`. The monomials of `Sym^b(V)` have the sums of the
weights of their letters. -/
theorem weightMaps_ne_bot_of_y [Fintype I] (hm₀ : m₀ < 0) {b : ℕ}
    (hQ : ∀ x ∈ Q, x.2 < 0 ∧ (x.2 = m₀ → ∀ a, x.1 ≠ .inr (.inr a))) (hQP : Q ⊆ P)
    (hP : ∀ a, ((.inr (.inr a) : Fin n ⊕ (I ⊕ I)), m₀) ∈ P)
    (h : weightMaps (lineOp n (τ.tensor (sym K p b)))
      (modeEnergy n p δ fun x => k x.1 + ∑ i, (x.2.1 i : ℤ) * δ (.inr (.inr i)) m₀)
      (tensorIn _ (letterSpan (commOPE K (linePar n p)) Q)) σ w ≠ ⊥) :
    weightMaps (lineOp n τ) (modeEnergy n p δ k) (tensorIn _ (letterSpan (commOPE K (linePar n p)) P)) σ w ≠ ⊥ := by
  have hγ : Function.Injective fun a : I => (.inr (.inr a) : Fin n ⊕ (I ⊕ I)) :=
    Sum.inr_injective.comp Sum.inr_injective
  refine weightMaps_ne_bot_of_blockMul (r := p) (γ := fun a => .inr (.inr a)) (fun _ => rfl) hγ hm₀
    (T := symAll K p) rfl (S := sym K p b) (isHom_sigmaIncl _ b) (symAll_op_one K p)
    (A := fun x a => if x.2 = a then Finsupp.single x.1 1 else 0) (fun x a u => ?_) (fun x a => ?_)
    (fun x hx => ⟨(hQ x hx).1, fun e ⟨a, ha⟩ => (hQ x hx).2 e a ha.symm⟩) hQP hP h
  · rw [symAll_op_mulAll]
    refine congrArg₂ (· + ·) rfl ?_
    split_ifs
    · rw [Finsupp.linearCombination_single, one_smul]
    · rw [map_zero]
  · change (if x.2 = a then Finsupp.single (Sum.inr (Sum.inr x.1)) 1 else (0 : _ →₀ K)) = _
    split_ifs
    · rw [Finsupp.mapDomain_single]
    · rw [Finsupp.mapDomain_zero]

namespace Hook

/-- **The block of the letters `x_a`, `t_s` of one mode.** Let `S` be a set of rows that contains the rows of `I`, and
let the letters `t_s₍ₘ₀₎`, `s ∈ S`, and `x_a₍ₘ₀₎` belong to `P`. A nonzero equivariant map to
`(τ ⊗ Sym^b(V_S^*)) ⊗ F` with letters in `Q` gives a nonzero equivariant map of the same weight to `τ ⊗ F` with letters
in `P`, if the letters of `Q` belong to `P` and not to the block. The monomials of `Sym^b(V_S^*)` have the sums of the
weights of their letters. -/
theorem weightMaps_ne_bot_of_rows {S : Finset (Row n I)} (hS : ∀ a, (.inr a : Row n I) ∈ S) (hm₀ : m₀ < 0) {b : ℕ}
    (hQ : ∀ x ∈ Q, x.2 < 0 ∧ (x.2 = m₀ → ∀ i ∈ S, x.1 ≠ rowLetter i)) (hQP : Q ⊆ P)
    (hP : ∀ i ∈ S, (rowLetter i, m₀) ∈ P)
    (h : weightMaps (lineOp n (τ.tensor (setInner hS (sym K (setPar p S) b).twist)))
      (modeEnergy n p δ fun x => k x.1 + ∑ i, (x.2.1 i : ℤ) * δ (rowLetter i.1) m₀)
      (tensorIn _ (letterSpan (commOPE K (linePar n p)) Q)) σ w ≠ ⊥) :
    weightMaps (lineOp n τ) (modeEnergy n p δ k) (tensorIn _ (letterSpan (commOPE K (linePar n p)) P)) σ w ≠ ⊥ := by
  have hγ : Function.Injective fun i : S => rowLetter i.1 := rowLetter_injective.comp Subtype.val_injective
  let T : GlRep K p (Σ b, SymIndex (setPar p S) b) := setInner hS (symAll K (setPar p S)).twist
  have hT : ∀ (x : I × I) u, T.op x u = -Parity.koszulSign K (p x.1) (p x.1 + p x.2) •
      (symAll K (setPar p S)).op (innerRow hS x.2, innerRow hS x.1) u := fun x u => twist_op _ _ u
  -- the images of the letters `x_a` under the matrix units
  let A : I × I → S → S →₀ K := fun x i => Sum.elim (fun _ => 0) (fun a => if x.1 = a then
    -Parity.koszulSign K (p x.1 + p x.2) (p a) • Finsupp.single (innerRow hS x.2) 1 else 0) i.1
  refine weightMaps_ne_bot_of_blockMul (r := setPar p S) (γ := fun i => rowLetter i.1) (fun i => ?_) hγ hm₀ (T := T)
    rfl (S := setInner hS (sym K (setPar p S) b).twist)
    ⟨fun x => map_twist_op (isHom_sigmaIncl (fun b => sym K (setPar p S) b) b).map_op
      (innerRow hS x.1, innerRow hS x.2), (isHom_sigmaIncl (fun b => sym K (setPar p S) b) b).map_sign⟩
    (fun x => by rw [hT, symAll_op_one, smul_zero]) (A := A) (fun x i u => ?_) (fun x i => ?_)
    (fun x hx => ⟨(hQ x hx).1, fun e ⟨i, hi⟩ => (hQ x hx).2 e i.1 i.2 hi.symm⟩) hQP (fun i => hP i.1 i.2) h
  · obtain ⟨s | a, hi⟩ := i <;> rfl
  · -- the matrix units act on the variables as on the letters
    rw [hT, hT, symAll_op_mulAll, smul_add, map_smul, smul_comm (Parity.koszulSign K _ (setPar p S i)),
      Parity.add_comm (setPar p S (innerRow hS x.2))]
    refine congrArg₂ (· + ·) rfl ?_
    obtain ⟨s | a, hi⟩ := i
    · have h1 : innerRow hS x.1 ≠ ⟨.inl s, hi⟩ := fun h => Sum.inr_ne_inl (congrArg Subtype.val h)
      rw [ite_eq_right h1, smul_zero]
      exact (map_zero _).symm
    · change _ = Finsupp.linearCombination K _ (if x.1 = a then _ else 0)
      by_cases h1 : x.1 = a
      · subst h1
        rw [ite_eq_left (show innerRow hS x.1 = ⟨.inr x.1, hi⟩ from rfl), ite_eq_left rfl, map_smul,
          Finsupp.linearCombination_single, one_smul, Parity.koszulSign_comm]
      · have h2 : innerRow hS x.1 ≠ ⟨.inr a, hi⟩ := fun h => h1 (Sum.inr_injective (congrArg Subtype.val h))
        rw [ite_eq_right h1, ite_eq_right h2, smul_zero, map_zero]
  · obtain ⟨s | a, hi⟩ := i
    · exact Finsupp.mapDomain_zero.symm
    · change (if x.1 = a then -Parity.koszulSign K (p x.1 + p x.2) (p a) • Finsupp.single (Sum.inr (Sum.inl x.2)) 1
        else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)) = Finsupp.mapDomain _ (if x.1 = a then _ else 0)
      split_ifs
      · rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_single]
        rfl
      · rw [Finsupp.mapDomain_zero]

end Hook

end NonZero

end W1Infinity.BRST
