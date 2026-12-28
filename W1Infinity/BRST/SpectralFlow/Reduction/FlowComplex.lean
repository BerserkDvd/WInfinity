module

public import W1Infinity.BRST.Cohomology.ModuleCohomology
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowOperators

import W1Infinity.BRST.GlLie
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The spectral flow of the complex of the Drinfeld–Sokolov reduction

The BRST complex `V^Ψ(𝔤𝔩(M+n|L)) ⊗ ghosts(𝔪)` of the Drinfeld–Sokolov reduction is a vertex superalgebra, and it acts on
the complex with the letters of a representation `ρ`. This file contains the spectral flow of this module that belongs
to the BRST operator `Q^g` of `FlowOperators`. Let `f_r` be the flows of the rows (`rowFlow`).

* `complexFlow`: the flow of the generators. The current `E_rs` and the ghost `b_{rs}` have the charge `f_r - f_s`, and
  the ghost `c^{rs}` has the opposite charge. Only the currents `E_rr` have constants.
* `complexFlowAct`: **the complex with letters as a module over the BRST complex with a flow.** The generators act by
  the shifted modes and by the constants (`complexFlowAct_curr`, `complexFlowAct_c`, `complexFlowAct_b`).
  `complexFlowAct_E` and `complexFlowAct_matrixCurrent` contain the modes of the bilinears of the ghosts. The subspace
  `V^Ψ_ρ ⊗ ghosts(𝔪)` is stable (`complexFlowAct_mem_weyl`). For `g = 0` the elements of the complex act by their modes
  (`complexFlowAct_zero`).
* `complexFlowAct_brst`: **the zero mode of the BRST vector for the module with a flow is the operator `Q^g`.** So the
  BRST operator with the constraints `E_{i,i+1}(z) = -z^{μ_i}` on the original module is the usual BRST operator on the
  module with the flow.
* `flowComplex`: **the complex `V^Ψ_ρ ⊗ ghosts(𝔪)` with a flow** as a module over the BRST complex in the sense of
  `ComplexModule`, with the operator of the ghost number. Its BRST operator is `Q^g` (`flowComplex_Q`). So the general
  statements on modules over BRST complexes hold for `Q^g`. For example, the square of `Q^g` is zero (`flowQ_flowQ`).
* `toComplexExt_flowAct`: **the flows of the affine algebra of `𝔭` and of the complex are compatible.** The hatted
  current `Ê_x` of the complex acts for the module with a flow like the generator `Ê_x` of the affine algebra of `𝔭` for
  the flow `flowAct`.

*Proofs.* The modes of a product `x₍₋₁₎y` for a module with a flow are the shifted modes, plus corrections from the
singular terms in the product of `x` and `y` (`VertexSuperModule.act_prod_of_shifted`). For the bilinears `b_j₍₋₁₎c^i`
of the ghosts only `i = j` gives a correction, and it is a constant. Let `q_i` be the charge of the ghost `c^i`.

1. The BRST vector is the sum of the vectors `c^a₍₋₁₎(E_a + ½ J_a)` with the ghost currents `J_a`, and of the vector
   `∑_a character(a) c^a`. The two factors `c^a` and `E_a + ½ J_a` have opposite charges, and their product has no
   singular terms, because `𝔪` is nilpotent. So the zero modes of these vectors do not change. The second part gives
   `∑_i c^{i,i+1}₍μ_i₎`.
2. The operator of the ghost number is the zero mode of `-∑_a b_a₍₋₁₎c^a`, and the flow changes this zero mode only by a
   constant. So the ghost numbers add up in the products `u₍ₘ₎x` also for the module with a flow (`num_complexFlowAct`).
3. In the hatted current `Ê_x = E_x ± ∑ f_xi^j b_j₍₋₁₎c^i` the terms with `i = j` are different from zero only for a
   diagonal matrix unit `x = E_rr`. In this case the corrections add up to the number `-∑_i (-1)^{|i|} f_xi^i q_i`. It
   is equal to `∑_s f_s str(ad E_rr ad E_ss)`, where the supertrace runs over the matrix units of positive degree. By
   definition (`hatForm`) this supertrace is the form of the hatted currents minus the form of the currents. So the
   corrections account for the difference of the constants of `Ê_rr` in the flow of the affine algebra of `𝔭` and of
   `E_rr` in the flow of the complex.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA VertexSuperAlgebra LinearOPE
open W1Infinity.Algebra hiding invFact
open Cohomology (ComplexModule VertexSuperModule)

namespace Hook

open Cohomology (inverseHom MatterCurrents GhostFields)
open Cohomology.GlSuper (gl glBracket_apply f_diag diagWt)

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-! ### The flow of the generators -/

omit [Algebra ℚ K] in
/-- The constants of the flow of the currents of `𝔤𝔩` by `∑_s f_s E_ss` are compatible with the brackets. -/
private theorem glConst_lin {R : Type*} [Fintype R] [DecidableEq R] (r : R → Parity) (f : R → K) (a : K)
    (x y : R × R) : Finsupp.linearCombination K (fun x : R × R => if x.1 = x.2 then ∑ s, f s *
      (a * strForm r x (s, s) + strace r x * strace r (s, s)) else 0) (glBracket r x y) =
        -(f y.1 - f y.2) * (glOPE r a 1).double x y := by
  have h0 : (fun x : R × R => if x.1 = x.2 then ∑ s, f s * (a * strForm r x (s, s) + strace r x * strace r (s, s))
      else 0) = fun x => ∑ s, f s * (glOPE r a 1).double x (s, s) := funext fun x => by
    split_ifs with h
    · exact Finset.sum_congr rfl fun s _ => by simp only [glOPE, one_mul]
    · refine (Finset.sum_eq_zero fun s _ => ?_).symm
      simp only [glOPE, one_mul, form_diag_eq_zero h, mul_zero]
  rw [h0]
  refine (glOPE_isLie r a 1).linComb_sum_double (e := fun s => (s, s)) (q := fun x => f x.1 - f x.2)
    (fun s => Parity.add_self _) (fun a' b => ?_) x y
  refine (Finset.sum_congr rfl fun s _ => congrArg _ (linComb_glBracket r b (s, s) _)).trans ?_
  exact sum_bracket_diag r f (fun z => (glOPE r a 1).double z a') b

variable (p) in
/-- **The spectral flow of the generators of the complex**: the current `E_rs` and the ghost `b_{rs}` have the charge
`f_r - f_s`, and the ghost `c^{rs}` has the charge `f_s - f_r`, where `f` is the flow of the rows. The constant of
`E_rr` is `∑_s f_s (E_rr, E_ss)` with the form of the currents of `V^Ψ(𝔤𝔩(M+n|L))`. -/
def complexFlow : (complexOPE p q Ψ).Flow where
  charge := Sum.elim (fun x => rowFlow I g x.1 - rowFlow I g x.2)
    (Sum.elim (fun a => ghostShift g a) fun a => -ghostShift g a)
  const := Sum.elim (fun x => if x.1 = x.2 then ∑ s : Row n I, (rowFlow I g s : K) *
    ((Ψ - sdim K (rowParity (n := n) p)) * strForm (rowParity (n := n) p) x (s, s) +
      strace (rowParity (n := n) p) x * strace (rowParity (n := n) p) (s, s)) else 0) fun _ => 0
  lin a b c hc := by
    classical
    rcases a with x | a <;> rcases b with y | b <;> try exact absurd hc (Finset.notMem_empty _)
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
    exact charge_of_mem_support (rowFlow I g) hz
  simple a b h := by
    have h1 : ∀ (i j : Pos I q) (c : K), (if i = j then c else 0) ≠ 0 → i = j := fun i j c h =>
      by_contra fun h2 => h (ite_eq_right h2)
    rcases a with x | a | a <;> rcases b with y | b | b <;> try exact absurd rfl h
    · rw [h1 _ _ _ h]; exact add_neg_cancel _
    · rw [h1 _ _ _ h]; exact neg_add_cancel _
  double a b h := by
    rcases a with x | a <;> rcases b with y | b <;> try exact absurd rfl h
    refine charge_of_form_ne_zero (K := K) (r := rowParity p) (a := Ψ - sdim K (rowParity (n := n) p)) (rowFlow I g)
      fun h1 => h ?_
    change _ * strForm (rowParity p) x y + 1 * _ = 0
    rw [one_mul, h1]
  const_charge a h := by
    rcases a with x | a
    · exact ite_eq_right fun h1 => h (by change rowFlow I g x.1 - rowFlow I g x.2 = 0; rw [h1, sub_self])
    · rfl
  const_par a h := by
    rcases a with x | a
    · refine ite_eq_right fun h1 => ?_
      change rowParity p x.1 + rowParity p x.2 = _ at h
      rw [h1, Parity.add_self] at h
      exact absurd h (by decide)
    · rfl
  const_lin a b h := by
    rcases a with x | a <;> rcases b with y | b
    · refine (Finsupp.linearCombination_mapDomain K _ _).trans
        ((glConst_lin (rowParity (n := n) p) (fun s => (rowFlow I g s : K)) _ x y).trans ?_)
      have h1 : (((rowFlow I g x.1 - rowFlow I g x.2 : ℤ) : K)) +
          ((rowFlow I g y.1 - rowFlow I g y.2 : ℤ) : K) = 0 := by exact_mod_cast congrArg (Int.cast (R := K)) h
      change _ = (((rowFlow I g x.1 - rowFlow I g x.2 : ℤ) : K)) * (glOPE _ _ _).double x y
      push_cast at h1 ⊢
      linear_combination -(glOPE (rowParity (n := n) p) (Ψ - sdim K (rowParity (n := n) p)) 1).double x y * h1
    · exact (map_zero _).trans (mul_zero _).symm
    · exact (map_zero _).trans (mul_zero _).symm
    · exact (Finsupp.linearCombination_mapDomain K _ _).trans ((map_zero _).trans (mul_zero _).symm)

/-- **The complex with the letters of `ρ` as a module over the BRST complex with a flow**: the spectral flow
`complexFlow` of the module on which the elements of the BRST complex act by their modes. -/
def complexFlowAct : VertexSuperModule K (HookComplex p q Ψ) (ComplexExt q Ψ ρ) :=
  ((complexFlow p q g Ψ).module (VertexSuperModule.ofHom (extendHom (complexRep q Ψ ρ)))).comap
    (inverseHom (complexHom p q Ψ) (complexHom_bijective p q Ψ))

/-! ### The modes of the generators -/

/-- The modes of the generators of the complex for the module with a flow. -/
private theorem complexFlowAct_gen (k : ℤ) (a) (v : ComplexExt q Ψ ρ) :
    (complexFlowAct q g Ψ ρ).act k (complexHom p q Ψ (Voa.gen _ a)) v =
      prod (𝕜 := K) (k + (complexFlow p q g Ψ).charge a) (complexIncl q Ψ ρ (complexHom p q Ψ (Voa.gen _ a))) v +
        if k = 0 then (complexFlow p q g Ψ).const a • v else 0 := by
  change ((complexFlow p q g Ψ).module _).act k (inverseHom _ _ (complexHom p q Ψ (Voa.gen _ a))) v =
    prod (𝕜 := K) _ (extendHom _ (inverseHom _ _ (complexHom p q Ψ (Voa.gen _ a)))) v + _
  rw [Cohomology.inverseHom_apply, LinearOPE.Flow.module_gen]
  rfl

/-- **The modes of the currents** for the module with a flow: `E_rs` acts by `E_rs₍ₖ₊f_r-f_s₎`, and for `k = 0` the
constant of `E_rs` in `complexFlow` is added. It is zero for `r ≠ s`. -/
theorem complexFlowAct_curr (k : ℤ) (x : Row n I × Row n I) (v : ComplexExt q Ψ ρ) :
    (complexFlowAct q g Ψ ρ).act k (hookCurr p q Ψ x) v =
      prod (𝕜 := K) (k + (rowFlow I g x.1 - rowFlow I g x.2)) (complexIncl q Ψ ρ (hookCurr p q Ψ x)) v +
        if k = 0 then (complexFlow p q g Ψ).const (.inl x) • v else 0 := by
  rw [← complexHom_curr]; exact complexFlowAct_gen q g Ψ ρ k _ v

/-- **The modes of the ghosts** `c` for the module with a flow: `c^{rs}` acts by `c^{rs}₍ₖ₊f_s-f_r₎`. -/
theorem complexFlowAct_c (k : ℤ) (a : Pos I q) (v : ComplexExt q Ψ ρ) :
    (complexFlowAct q g Ψ ρ).act k ((hookGhosts p q Ψ).c a) v =
      prod (𝕜 := K) (k + ghostShift g a) (complexIncl q Ψ ρ ((hookGhosts p q Ψ).c a)) v := by
  rw [← complexHom_c]
  refine (complexFlowAct_gen q g Ψ ρ k _ v).trans ?_
  change _ + (if k = 0 then (0 : K) • v else 0) = _
  rw [zero_smul, ite_self, add_zero]
  rfl

/-- **The modes of the ghosts** `b` for the module with a flow: `b_{rs}` acts by `b_{rs}₍ₖ₊f_r-f_s₎`. -/
theorem complexFlowAct_b (k : ℤ) (a : Pos I q) (v : ComplexExt q Ψ ρ) :
    (complexFlowAct q g Ψ ρ).act k ((hookGhosts p q Ψ).b a) v =
      prod (𝕜 := K) (k - ghostShift g a) (complexIncl q Ψ ρ ((hookGhosts p q Ψ).b a)) v := by
  rw [← complexHom_b]
  refine (complexFlowAct_gen q g Ψ ρ k _ v).trans ?_
  change _ + (if k = 0 then (0 : K) • v else 0) = _
  rw [zero_smul, ite_self, add_zero]
  rfl

/-- **The complex `V^Ψ_ρ ⊗ ghosts(𝔪)` is stable** under the modes of the module with a flow. -/
theorem complexFlowAct_mem_weyl (k : ℤ) (u : HookComplex p q Ψ) {v : ComplexExt q Ψ ρ}
    (hv : v ∈ weyl (complexRep q Ψ ρ)) : (complexFlowAct q g Ψ ρ).act k u v ∈ weyl (complexRep q Ψ ρ) := by
  refine VertexSuperModule.act_mem_of_gen
    (S := (complexFlow p q g Ψ).module (VertexSuperModule.ofHom (extendHom (complexRep q Ψ ρ))))
    (N := weyl (complexRep q Ψ ρ)) (fun a n v hv => ?_) _ _ hv
  rw [LinearOPE.Flow.module_gen]
  refine add_mem (prod_mem_weyl _ _ _ hv) ?_
  split_ifs
  · exact Submodule.smul_mem _ _ hv
  · exact zero_mem _

/-- **Without a flow** the elements `u` of the BRST complex act by their modes `u₍ₖ₎` in the complex with letters. -/
theorem complexFlowAct_zero (k : ℤ) (u : HookComplex p q Ψ) (v : ComplexExt q Ψ ρ) :
    (complexFlowAct q (fun _ => 0) Ψ ρ).act k u v = prod (𝕜 := K) k (complexIncl q Ψ ρ u) v := by
  rw [complexFlowAct, LinearOPE.Flow.module_eq_self _ (fun a => ?_) fun a => ?_]
  · rfl
  · rcases a with x | a | a
    · exact (congrArg₂ _ (rowFlow_zero x.1) (rowFlow_zero x.2)).trans (sub_self 0)
    · exact ghostShift_zero a
    · exact (congrArg _ (ghostShift_zero a)).trans _root_.neg_zero
  · rcases a with x | a
    · change (if _ then _ else _) = _
      simp only [rowFlow_zero, Int.cast_zero, zero_mul, Finset.sum_const_zero, ite_self]
    · rfl

/-! ### The modes of the ghost currents -/

/-- **The modes of the bilinears** `b_j₍₋₁₎c^i` of the ghosts for the module with a flow. Let `q_i` be the charge of the
ghost `c^i` (`ghostShift`). Then `b_j₍₋₁₎c^i` acts by `(b_j₍₋₁₎c^i)₍ₘ₊q_i-q_j₎`, and for `i = j` and `m = 0` one has to
subtract the number `(-1)^{|i|} q_i`. -/
theorem complexFlowAct_E (j i : Pos I q) (m : ℤ) (v : ComplexExt q Ψ ρ) :
    (complexFlowAct q g Ψ ρ).act m ((hookGhosts p q Ψ).E j i) v =
      prod (𝕜 := K) (m + (ghostShift g i - ghostShift g j)) (complexIncl q Ψ ρ ((hookGhosts p q Ψ).E j i)) v -
        if m = 0 ∧ i = j then ((posLie K p q).s i * ghostShift g i) • v else 0 := by
  set S := VertexSuperModule.ofHom (complexIncl q Ψ ρ)
  have hbc := (hookGhosts p q Ψ).bc j i
  -- only the first two terms in the formula for products of shifted elements are different from zero
  refine (VertexSuperModule.act_prod_of_shifted (S := S) ((hookGhosts p q Ψ).b_par j) ((hookGhosts p q Ψ).c_par i)
    (k := -ghostShift g j) (l := ghostShift g i) (fun k v => complexFlowAct_b q g Ψ ρ k j v)
    (fun k v => complexFlowAct_c q g Ψ ρ k i v) (-1) m v).trans ?_
  rw [finiteSum_eq_sum_range (N := 2) fun k hk => by
    rw [show (-1 : ℤ) + k = ((k - 1 : ℕ) : ℤ) by omega, hbc, ite_eq_right fun h => by omega, map_zero,
      LinearMap.zero_apply, smul_zero], Finset.sum_range_succ, Finset.sum_range_one, genChoose_zero_right, one_smul,
    genChoose_one_right, Nat.cast_zero, Nat.cast_one, add_zero, sub_zero, neg_add_cancel, sub_eq_add_neg _ (ite _ _ _),
    show m + -ghostShift g j + ghostShift g i = m + (ghostShift g i - ghostShift g j) by ring]
  refine congrArg₂ _ rfl ?_
  have h0 := hbc 0
  rw [Nat.cast_zero] at h0
  rw [h0]
  by_cases e : j = i
  · subst e
    rw [ite_eq_left ⟨rfl, rfl⟩, map_smul, LinearMap.smul_apply, sub_self, add_zero]
    by_cases hm : m = 0
    · rw [ite_eq_left ⟨hm, rfl⟩, hm, zero_sub, S.vac_neg_one, smul_smul, ← neg_smul]
      push_cast
      congr 1; ring
    · rw [ite_eq_right fun h => hm h.1, S.vac_ne _ _ (by omega), smul_zero, smul_zero, _root_.neg_zero]
  · rw [ite_eq_right fun h => e h.1, ite_eq_right fun h => e h.2.symm, map_zero, LinearMap.zero_apply, smul_zero,
      _root_.neg_zero]

/-- **The modes of the ghost currents of matrices** for the module with a flow. Let `R` be a matrix with the indices
`i, j ∈ 𝔪`, and let the charges of all bilinears `b_j₍₋₁₎c^i` with `R_i^j ≠ 0` be equal to `d`. Then the current
`J_R = ± ∑ R_i^j b_j₍₋₁₎c^i` acts by `J_R₍ₘ₊d₎` and by the constant `∓ ∑_i (-1)^{|i|} R_i^i q_i` for `m = 0`, where
`q_i` is the charge of `c^i`. -/
theorem complexFlowAct_matrixCurrent (r : Parity) {R : Pos I q → Pos I q → K} {d : ℤ}
    (h : ∀ i j, R i j ≠ 0 → ghostShift g i - ghostShift g j = d) (m : ℤ) (v : ComplexExt q Ψ ρ) :
    (complexFlowAct q g Ψ ρ).act m ((hookGhosts p q Ψ).matrixCurrent r R) v =
      prod (𝕜 := K) (m + d) (complexIncl q Ψ ρ ((hookGhosts p q Ψ).matrixCurrent r R)) v -
        if m = 0 then (Parity.koszulSign K r r * ∑ i, R i i * ((posLie K p q).s i * ghostShift g i)) • v else 0 := by
  have h1 : ∀ i j, (complexFlowAct q g Ψ ρ).act m (R i j • (hookGhosts p q Ψ).E j i) v =
      prod (𝕜 := K) (m + d) (complexIncl q Ψ ρ (R i j • (hookGhosts p q Ψ).E j i)) v -
        if j = i then (if m = 0 then (R i j * ((posLie K p q).s i * ghostShift g i)) • v else 0) else 0 := fun i j => by
    by_cases h0 : R i j = 0
    · simp only [h0, zero_smul, zero_mul, map_zero, LinearMap.zero_apply, ite_self, sub_zero]
    · rw [map_smul, LinearMap.smul_apply, complexFlowAct_E, h i j h0, map_smul, map_smul, LinearMap.smul_apply,
        smul_sub]
      congr 1
      by_cases e : i = j
      · subst e
        by_cases hm : m = 0 <;> simp [hm, smul_smul]
      · simp [e, Ne.symm e]
  rw [GhostFields.matrixCurrent, map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_sum,
    map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  simp only [map_sum, LinearMap.sum_apply, h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    smul_sub]
  congr 1
  split_ifs with hm
  · rw [← Finset.sum_smul, smul_smul]
  · rw [Finset.sum_const_zero, smul_zero]

/-! ### The BRST operator -/

/-- The zero mode of the BRST vector without the character is not changed by the flow. -/
private theorem complexFlowAct_plain (v : ComplexExt q Ψ ρ) :
    (complexFlowAct q g Ψ ρ).act 0 (plainMatter p q Ψ).q v = plainQ q Ψ ρ v := by
  set F := hookGhosts p q Ψ
  set M := plainMatter p q Ψ
  -- the bracket of two elements of `𝔪` contains none of these elements, because all degrees are positive
  have h0 : ∀ a i : Pos I q, (posLie K p q).f a i i = 0 := fun a i => by
    by_contra h
    have h1 := deg_of_ne_zero p q h
    have h2 := a.2
    omega
  have h0' : ∀ a i : Pos I q, (posLie K p q).f a i a = 0 := fun a i => by
    by_contra h
    have h1 := deg_of_ne_zero p q h
    have h2 := i.2
    omega
  -- the currents `2 E_a + J_a` act by shifted modes
  have h1 : ∀ (a : Pos I q) (m : ℤ) (v : ComplexExt q Ψ ρ), (complexFlowAct q g Ψ ρ).act m (M.K a + M.tot a) v =
      prod (𝕜 := K) (m + -ghostShift g a) (complexIncl q Ψ ρ (M.K a + M.tot a)) v := fun a m v => by
    have h2 : (complexFlowAct q g Ψ ρ).act m (M.K a) v =
        prod (𝕜 := K) (m + -ghostShift g a) (complexIncl q Ψ ρ (M.K a)) v := by
      refine (complexFlowAct_curr q g Ψ ρ m a.1 v).trans ?_
      have h3 : (complexFlow p q g Ψ).const (.inl a.1) = 0 := ite_eq_right fun h => by
        have h4 := a.2
        unfold deg at h4
        rw [h, sub_self] at h4
        exact lt_irrefl _ h4
      rw [h3, zero_smul, ite_self, add_zero, ghostShift, neg_sub]
      rfl
    have h3 := complexFlowAct_matrixCurrent q g Ψ ρ ((posLie K p q).par a) (R := (posLie K p q).f a)
      (d := -ghostShift g a) (fun i j h => by
        rw [ghostShift_of_ne_zero g (x := a.1) h, ghostShift, neg_sub]) m v
    simp only [h0, zero_mul, Finset.sum_const_zero, mul_zero, zero_smul, ite_self, sub_zero] at h3
    simp only [MatterCurrents.tot, map_add, LinearMap.add_apply, h2]
    exact congrArg _ (congrArg _ h3)
  -- the products of the ghosts `c^a` with these currents are regular, so the normal ordered products are not shifted
  have h2 : ∀ a : Pos I q, (complexFlowAct q g Ψ ρ).act 0 (prod (𝕜 := K) (-1) (F.c a) (M.K a + M.tot a)) v =
      prod (𝕜 := K) 0 (complexIncl q Ψ ρ (prod (𝕜 := K) (-1) (F.c a) (M.K a + M.tot a))) v := fun a => by
    refine (VertexSuperModule.act_prod_of_shifted_of_regular (S := VertexSuperModule.ofHom (complexIncl q Ψ ρ))
      (F.c_par a) (y := M.K a + M.tot a) (r := (posLie K p q).par a) (by rw [map_add, M.par, M.tot_par])
      (k := ghostShift g a) (l := -ghostShift g a) (fun k v => complexFlowAct_c q g Ψ ρ k a v) (h1 a)
      (fun k hk => ?_) 0 v).trans ?_
    · have h3 := F.c_matrixCurrent (R := (posLie K p q).f a) (r := (posLie K p q).par a)
        (fun i j => (posLie K p q).hom a i j) a (k - 1)
      simp only [h0', zero_smul, Finset.sum_const_zero, smul_zero, ite_self] at h3
      rw [show (-1 : ℤ) + k = ((k - 1 : ℕ) : ℤ) by omega, MatterCurrents.tot, map_add, map_add, M.cK, zero_add,
        zero_add]
      exact h3
    · rw [zero_add, add_neg_cancel]
      rfl
  have h3 : plainQ q Ψ ρ v = prod (𝕜 := K) 0 (complexIncl q Ψ ρ M.q) v :=
    congrArg (fun u => prod (𝕜 := K) 0 u v) (M.isComplexHom_map (complexIncl q Ψ ρ)).map_q.symm
  rw [h3, MatterCurrents.q, map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_sum, map_sum,
    map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  exact congrArg _ (Finset.sum_congr rfl fun a _ => h2 a)

/-- **The BRST operator with a flow is the zero mode of the BRST vector** for the module with a flow. -/
theorem complexFlowAct_brst (v : ComplexExt q Ψ ρ) :
    (complexFlowAct q g Ψ ρ).act 0 (hookMatter p q Ψ).q v = flowQ q g Ψ ρ v := by
  rw [hookMatter_q, map_add, LinearMap.add_apply, complexFlowAct_plain, flowQ, LinearMap.add_apply, characterVector,
    map_sum, LinearMap.sum_apply, flowCharacterQ, LinearMap.sum_apply]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, complexFlowAct_c, zero_add]

/-! ### The complex with a flow -/

/-- The zero mode of the vector `∑_a b_a₍₋₁₎c^a` for the module with a flow differs from its zero mode without a flow by
a constant. -/
private theorem exists_numState : ∃ c : K, ∀ x : ComplexExt q Ψ ρ, (complexFlowAct q g Ψ ρ).act 0
    (hookGhosts p q Ψ).numState x = -(complexExtGhosts q Ψ ρ).num x - c • x := by
  refine ⟨∑ i : Pos I q, (posLie K p q).s i * ghostShift g i, fun x => ?_⟩
  have h : (hookGhosts p q Ψ).numState = ∑ i, (hookGhosts p q Ψ).E i i := rfl
  rw [h, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun i _ => complexFlowAct_E q g Ψ ρ i i 0 x]
  simp only [sub_self, add_zero, and_self, ite_true, Finset.sum_sub_distrib, ← Finset.sum_smul]
  refine congrArg₂ _ ?_ rfl
  rw [GhostFields.num, LinearMap.neg_apply, neg_neg]
  refine (LinearMap.sum_apply _ _ _).symm.trans (congrArg (fun u : Module.End K _ => u x) ?_)
  rw [← map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun a _ => (complexIncl q Ψ ρ).map_prod _ _ _)

/-- **The ghost numbers add up** in the products `u₍ₘ₎x` for the module with a flow. -/
theorem num_complexFlowAct (m : ℤ) (u : HookComplex p q Ψ) (x : ComplexExt q Ψ ρ) :
    (complexExtGhosts q Ψ ρ).num ((complexFlowAct q g Ψ ρ).act m u x) =
      (complexFlowAct q g Ψ ρ).act m ((hookGhosts p q Ψ).num u) x +
        (complexFlowAct q g Ψ ρ).act m u ((complexExtGhosts q Ψ ρ).num x) := by
  obtain ⟨c, hc⟩ := exists_numState q g Ψ ρ
  have h := (complexFlowAct q g Ψ ρ).even_zero_act (hookGhosts p q Ψ).numState_even u m x
  rw [hc, hc, map_sub, map_neg, map_smul] at h
  rw [show (hookGhosts p q Ψ).num u = -prod (𝕜 := K) 0 (hookGhosts p q Ψ).numState u from rfl, map_neg,
    LinearMap.neg_apply]
  linear_combination (norm := module) (-1 : K) • h

/-- **The complex `V^Ψ_ρ ⊗ ghosts(𝔪)` with a flow**, as a module over the BRST complex `V^Ψ(𝔤𝔩(M+n|L)) ⊗ ghosts(𝔪)`: the
elements of the BRST complex act by the modes of the module `complexFlowAct`. The ghost number is the one of the complex
without a flow, so the vectors of `V^Ψ_ρ` have the ghost number zero. -/
def flowComplex : ComplexModule (hookMatter p q Ψ) (ComplexExt q Ψ ρ) where
  mod := complexFlowAct q g Ψ ρ
  num := (complexExtGhosts q Ψ ρ).num
  num_act := num_complexFlowAct q g Ψ ρ
  carrier := weyl (complexRep q Ψ ρ)
  act_mem m u _ hx := complexFlowAct_mem_weyl q g Ψ ρ m u hx

/-- **The BRST operator of the complex with a flow** is the operator `Q^g`. -/
theorem flowComplex_Q : (flowComplex q g Ψ ρ).Q = flowQ q g Ψ ρ := LinearMap.ext (complexFlowAct_brst q g Ψ ρ)

/-- **The square of the BRST operator with a flow is zero**, for arbitrary numbers `g(i)`. -/
theorem flowQ_flowQ (v : ComplexExt q Ψ ρ) : flowQ q g Ψ ρ (flowQ q g Ψ ρ v) = 0 := by
  rw [← flowComplex_Q]
  exact (flowComplex q g Ψ ρ).Q_sq (hookGhosts_positive p q Ψ) v

/-! ### The flow of the affine algebra of `𝔭` -/

/-- **The constants of the two flows.** The constant of `Ê_x` in the flow of the affine algebra of `𝔭` is the sum of the
constant of the current `E_x` and of the constant of the ghost current in `Ê_x`. -/
private theorem negFlow_const (x : Neg I q) : (negFlow p q g Ψ).const x = (complexFlow p q g Ψ).const (.inl x.1) -
    Parity.koszulSign K ((gl K (rowParity (n := n) p)).par x.1) ((gl K (rowParity (n := n) p)).par x.1) *
      ∑ i : Pos I q, Hatted.posMatrix (gl K (rowParity (n := n) p)) (deg q) x.1 i i *
        ((posLie K p q).s i * ghostShift g i) := by
  obtain ⟨⟨r, s⟩, hx⟩ := x
  change (if r = s then _ else (0 : K)) = (if r = s then _ else (0 : K)) - _
  by_cases h : r = s
  · subst h
    -- the form of the hatted currents is the sum of the form of the currents and of a supertrace
    have h1 : ∀ s : Row n I, columnForm p q Ψ (r, r) (s, s) = (Ψ - sdim K (rowParity (n := n) p)) *
        strForm (rowParity (n := n) p) (r, r) (s, s) + strace (rowParity (n := n) p) (r, r) *
          strace (rowParity (n := n) p) (s, s) + ∑ i : Pos I q, (posLie K p q).s i *
            ((diagWt s i.1 : K) * (gl K (rowParity (n := n) p)).f (r, r) i.1 i.1) := fun s => by
      rw [← hatForm_eq_columnForm p q Ψ hx (show deg q (s, s) ≤ 0 from (sub_self _).le)]
      refine congrArg₂ _ (congrArg _ (one_mul _)) (Finset.sum_congr rfl fun i _ => ?_)
      rw [Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ _) h, f_diag, ite_eq_left rfl]
      · rfl
      · rw [f_diag s, ite_eq_right fun e => hj (Subtype.ext e), zero_mul, mul_zero]
    have h2 : ∀ i : Pos I q, ∑ s : Row n I, (rowFlow I g s : K) * (diagWt s i.1 : K) = -(ghostShift g i : K) :=
      fun i => by simp [diagWt, mul_sub, ghostShift]
    rw [ite_eq_left rfl, ite_eq_left rfl, show (gl K (rowParity (n := n) p)).par (r, r) = Parity.even from
      Parity.add_self _, Parity.koszulSign_even_left, one_mul]
    have h3 : ∑ s : Row n I, (rowFlow I g s : K) * ∑ i : Pos I q, (posLie K p q).s i *
        ((diagWt s i.1 : K) * (gl K (rowParity (n := n) p)).f (r, r) i.1 i.1) =
          -∑ i : Pos I q, Hatted.posMatrix (gl K (rowParity (n := n) p)) (deg q) (r, r) i i *
            ((posLie K p q).s i * ghostShift g i) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h4 : ∀ s : Row n I, (rowFlow I g s : K) * ((posLie K p q).s i *
          ((diagWt s i.1 : K) * (gl K (rowParity (n := n) p)).f (r, r) i.1 i.1)) = (posLie K p q).s i *
            (gl K (rowParity (n := n) p)).f (r, r) i.1 i.1 * ((rowFlow I g s : K) * (diagWt s i.1 : K)) := fun s => by
        ring
      rw [Finset.sum_congr rfl fun s _ => h4 s, ← Finset.mul_sum, h2, Hatted.posMatrix]
      ring
    simp only [h1, mul_add, Finset.sum_add_distrib, h3]
    rw [← sub_eq_add_neg]
  · -- the matrix of `ad E_rs` has no diagonal entries for `r ≠ s`
    have h1 : ∀ i : Pos I q, Hatted.posMatrix (gl K (rowParity (n := n) p)) (deg q) (r, s) i i = 0 := fun i => by
      by_contra h1
      have h2 := Finsupp.mem_support_iff.mpr ((glBracket_apply K (rowParity (n := n) p) (r, s) i.1 i.1).trans_ne h1)
      rcases mem_support_glBracket h2 with ⟨e, e1⟩ | ⟨e, e1⟩
      · exact h ((congrArg Prod.fst e1).symm.trans e.symm)
      · exact h (e.symm.trans (congrArg Prod.snd e1))
    simp only [ite_eq_right h, h1, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]

/-- **The flows of the affine algebra of `𝔭` and of the complex are compatible**: the homomorphism `toComplexExt` maps
the modes of `c` for the module `flowAct` to the modes of the image of `c` for the module `complexFlowAct`. -/
theorem toComplexExt_flowAct (k : ℤ) (c : NegAlgebra p q Ψ) (v : NegExt q Ψ ρ) :
    toComplexExt q Ψ ρ ((flowAct q g Ψ ρ).act k c v) =
      (complexFlowAct q g Ψ ρ).act k (toComplex p q Ψ c) (toComplexExt q Ψ ρ v) := by
  -- it is enough to consider the generators
  refine VertexSuperModule.map_act_of_gen (S := flowAct q g Ψ ρ)
    (S' := (complexFlowAct q g Ψ ρ).comap (toComplex p q Ψ)) (N := ⊤) (θ := (toComplexExt q Ψ ρ).toLinearMap)
    (fun _ _ _ _ => trivial) (fun x m v _ => ?_) c k trivial
  have h1 : toComplex p q Ψ (Voa.gen _ x) = hookCurr p q Ψ x.1 + (hookGhosts p q Ψ).matrixCurrent
      ((gl K (rowParity (n := n) p)).par x.1) (Hatted.posMatrix (gl K (rowParity (n := n) p)) (deg q) x.1) :=
    (hat_hasOPE p q Ψ).lift_gen x
  have h2 : (toComplexExt q Ψ ρ).toLinearMap ((flowAct q g Ψ ρ).act m (Voa.gen _ x) v) =
      prod (𝕜 := K) (m + (rowFlow I g x.1.1 - rowFlow I g x.1.2))
        (complexIncl q Ψ ρ (toComplex p q Ψ (Voa.gen _ x))) (toComplexExt q Ψ ρ v) +
          if m = 0 then (negFlow p q g Ψ).const x • toComplexExt q Ψ ρ v else 0 := by
    rw [flowAct, LinearOPE.Flow.module_gen, map_add]
    refine congrArg₂ _ ?_ ?_
    · exact ((toComplexExt q Ψ ρ).map_prod _ _ _).trans (congrArg
        (fun u => prod (𝕜 := K) (m + (rowFlow I g x.1.1 - rowFlow I g x.1.2)) u (toComplexExt q Ψ ρ v))
          (toComplexExt_negIncl q Ψ ρ _))
    · split_ifs
      · exact map_smul _ _ _
      · exact map_zero _
  rw [h2]
  change _ = (complexFlowAct q g Ψ ρ).act m (toComplex p q Ψ (Voa.gen _ x)) (toComplexExt q Ψ ρ v)
  rw [h1, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, complexFlowAct_curr,
    complexFlowAct_matrixCurrent q g Ψ ρ _ (R := Hatted.posMatrix (gl K (rowParity (n := n) p)) (deg q) x.1)
      (d := rowFlow I g x.1.1 - rowFlow I g x.1.2) (fun i j h => ghostShift_of_ne_zero g h), negFlow_const]
  split_ifs
  · rw [sub_smul]; abel
  · abel

end Hook

end W1Infinity.BRST
