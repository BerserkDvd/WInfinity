module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistComplexRange
public import W1Infinity.BRST.SpectralFlow.Twist.TwistLowest
public import W1Infinity.BRST.LineOperators.Spaces.LettersTensor
public import W1Infinity.BRST.LineOperators.Spaces.HookComplexLetters
public import W1Infinity.BRST.LineOperators.Columns.PlainCharge

import Mathlib.Tactic.Ring

/-!
# The coefficient of a ghost in the BRST operator without the character

Let `ρ` be a representation of `𝔤𝔩(M+n|L)`, `V` the affine algebra of `𝔭` with the letters of `ρ` (`NegExt`), and `C`
the BRST complex with these letters (`ComplexExt`). The complex is the tensor product `M ⊗ Gh` of the affine algebra `M`
of `𝔤𝔩(M+n|L)` with the letters and of the algebra `Gh` of the ghosts of `𝔪` (`complexExtTensor`). For a matrix unit
`a ∈ 𝔪` this file defines the linear map

    Φ_a = (id ⊗ λ_a) ∘ Q₀ : V → M,

where `Q₀ = plainQ` is the BRST operator without the character and `λ_a` the coefficient of the ghost `c^a₍₋₁₎` in
`Gh` (`ghostCoeff`), and computes it on the vectors that the argument needs.

* `ghostCoeff`: **the coefficient `λ_a(v) = ε(b_a₍₀₎ v)` of `c^a₍₋₁₎`**, where `ε` is the coefficient of the vacuum
  (`ghostCounit`). It is `(-1)^{|a|}` on `c^a` and zero on the other ghosts `c^d` (`ghostCoeff_c`), and it vanishes on
  the images `G₍ₘ₎ v`, `m < 0`, of the bilinears `G = b_j₍₋₁₎c^i` (`ghostCoeff_E`).
* `rightContract_hat`: the hatted current `Ê_x = E_x + ∑ b c` of the complex acts, after the contraction with `λ_a`,
  by its creation modes as the current `E_x` of `M`: the bilinears of the ghosts drop out.
* `plainQ_letterMap`: **`Q₀ m = ∑_a c^a₍₋₁₎ (E_a m)` on the letters.**
* `plainCoeff`, `plainCoeff_op`, `plainCoeff_letterMap`, `plainCoeff_negWordOp`: **`Φ_a` commutes up to signs with the
  creation modes of the currents of the columns**, and `Φ_a(m) = ± E_a m` on the letters, with the signs `ghostSign`
  of the letters. So `Φ_a(u m) = ± u (E_a m)` for a word `u` in the creation modes of the currents of the columns.
* `rightContract_mem_twistGlRange`, `plainCoeff_mem_twistGlRange`: the contraction maps the span `R₊C` of the images of
  the letters `e_{u,m}` of the twist in the complex into their span `R₊M` in `M` (`twistGlRange`), and `Φ_a` maps
  `R₊V` into `R₊M`.

*Proof.* `Q₀` (super)commutes with the modes of the hatted currents of the columns (`plainQ_prod`), and
`complexExtTensor` is a homomorphism. The bilinear part `G` of a hatted current has the creation modes
`G₍ₘ₎ = ∑_{k ≥ 0} (b_j₍₋₁₋ₖ₎ c^i₍ₘ₊ₖ₎ ± c^i₍ₘ₋₁₋ₖ₎ b_j₍ₖ₎)`, `m < 0` (`borcherds_normal_order`); every term starts
with a creation operator of a ghost, which `ε` annihilates. The derivation `b_a₍₀₎` maps `G` to a multiple of a ghost
`b_j`, whose creation modes `ε` annihilates as well. On the letters the formula for `Q₀` is the formula of the BRST
operator on vectors without ghosts (`MatterCurrents.Q_of_no_ghosts`): the matter currents act on the letters by their
zero modes. The ghost `c^a₍₋₁₎` passes the letter `m_j` in the tensor product with the sign `(-1)^{|c^a||m_j|}`.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Infinity.VOA.CosetInvariants
open Cohomology (GhostFields SuperLie ghostFields MatterCurrents)
open scoped TensorProduct

/-! ### Functionals of the ghosts -/

section Ghosts

variable {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] {A : Type*} [Fintype A] [DecidableEq A] {g : SuperLie A 𝕜}
  {ε : Pairs 𝕜 g.ghostPar →ₗ[𝕜] 𝕜}

omit [Algebra ℚ 𝕜] in
/-- A linear map that vanishes on all terms of a finite sum vanishes on the sum. -/
theorem map_finiteSum_eq_zero {M N : Type*} [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N]
    (L : M →ₗ[𝕜] N) {f : ℕ → M} (h : ∀ k, L (f k) = 0) : L (finiteSum f) = 0 := by
  unfold finiteSum
  split_ifs
  · rw [map_sum]; exact Finset.sum_eq_zero fun k _ => h k
  · exact map_zero L

/-- **The product `b_a₍₀₎c^d`** after a linear functional: `ε(b_a₍₀₎c^d) = (-1)^{|d|} δ_{ad} ε(1)`. -/
theorem counit_b_c (a d : A) : ε (prod (𝕜 := 𝕜) 0 ((ghostFields g).b a) ((ghostFields g).c d)) =
    (if a = d then g.s d else 0) * ε (vac (𝕜 := 𝕜)) := by
  have h := (ghostFields g).bc a d 0
  rw [Nat.cast_zero] at h
  rw [h]
  split_ifs with h1 h2 h2
  · rw [map_smul, smul_eq_mul]
  · exact absurd h1.1 h2
  · exact absurd ⟨h2, rfl⟩ h1
  · rw [map_zero, zero_mul]

variable (hε : ∀ (x : A ⊕ A) (m : ℤ) (v : Pairs 𝕜 g.ghostPar), m < 0 →
  ε (prod (𝕜 := 𝕜) m (Voa.gen (pairOPE 𝕜 g.ghostPar) x) v) = 0)
include hε

/-- **A functional that annihilates the images of the creation operators of the ghosts annihilates the images of the
creation modes of the bilinears** `b_j₍₋₁₎c^i`: by the formula for the modes of a normal ordered product every term
starts with a creation operator of a ghost. -/
theorem counit_E (j i : A) {n : ℤ} (hn : n < 0) (v : Pairs 𝕜 g.ghostPar) :
    ε (prod (𝕜 := 𝕜) n ((ghostFields g).E j i) v) = 0 := by
  rw [GhostFields.E, borcherds_normal_order (𝕜 := 𝕜) v n ((ghostFields g).b_par j) ((ghostFields g).c_par i)]
  refine map_finiteSum_eq_zero ε fun k => ?_
  rw [map_add, map_smul]
  have h1 := hε (.inr j) (-1 - (k : ℤ)) (prod (𝕜 := 𝕜) (n + k) ((ghostFields g).c i) v) (by omega)
  have h2 := hε (.inl i) (n - 1 - (k : ℤ)) (prod (𝕜 := 𝕜) k ((ghostFields g).b j) v) (by omega)
  change ε (prod (𝕜 := 𝕜) (-1 - (k : ℤ)) (Voa.gen _ (.inr j)) _) +
    _ • ε (prod (𝕜 := 𝕜) (n - 1 - (k : ℤ)) (Voa.gen _ (.inl i)) _) = 0
  rw [h1, h2, smul_zero, add_zero]

/-- **The same after the derivation `b_a₍₀₎`**: `b_a₍₀₎` maps `b_j₍₋₁₎c^i` to a multiple of the ghost `b_j`, and the
images of the creation modes of `b_j` are annihilated as well. -/
theorem counit_b_E (a j i : A) {n : ℤ} (hn : n < 0) (v : Pairs 𝕜 g.ghostPar) :
    ε (prod (𝕜 := 𝕜) 0 ((ghostFields g).b a) (prod (𝕜 := 𝕜) n ((ghostFields g).E j i) v)) = 0 := by
  rw [prod_zero_deriv (𝕜 := 𝕜) v n ((ghostFields g).b_par a) ((ghostFields g).E_par j i), map_add, map_smul,
    counit_E hε j i hn, smul_zero, add_zero]
  -- the derivation `b_a₍₀₎` on the bilinear
  have h0 : prod (𝕜 := 𝕜) 0 ((ghostFields g).b a) ((ghostFields g).E j i) =
      Parity.koszulSign 𝕜 (g.ghostPar a) (g.ghostPar j) • (if a = i then g.s i else 0) • (ghostFields g).b j := by
    rw [GhostFields.E, prod_zero_deriv (𝕜 := 𝕜) _ (-1) ((ghostFields g).b_par a) ((ghostFields g).b_par j)]
    have h1 := (ghostFields g).bb a j 0
    have h2 := (ghostFields g).bc a i 0
    rw [Nat.cast_zero] at h1 h2
    rw [h1, h2, map_zero, LinearMap.zero_apply, zero_add]
    congr 1
    split_ifs with h3 h4 h4
    · rw [map_smul, prod_vac_neg_one]
    · exact absurd h3.1 h4
    · exact absurd ⟨h4, rfl⟩ h3
    · rw [map_zero, zero_smul]
  rw [h0, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul]
  change _ • _ • ε (prod (𝕜 := 𝕜) n (Voa.gen _ (.inr j)) v) = 0
  rw [hε _ n v hn, smul_zero, smul_zero]

end Ghosts

/-! ### The contraction of the second factor of a tensor product -/

section Tensor

variable {K : Type*} [Field K] [Algebra ℚ K] {V W : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]
  [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] (lam : W →ₗ[K] K)

/-- **The contraction `u ⊗ v ↦ λ(v) u`** of the second factor of a tensor product with a linear functional `λ`. -/
def rightContract : V ⊗[K] W →ₗ[K] V := TensorProduct.rid K V ∘ₗ LinearMap.lTensor V lam

omit [Algebra ℚ K] [VertexSuperAlgebra K V] [VertexSuperAlgebra K W] in
/-- The contraction of `u ⊗ v` is `λ(v) u`. -/
theorem rightContract_tmul (u : V) (v : W) : rightContract lam (u ⊗ₜ v) = lam v • u := by
  change TensorProduct.rid K V (LinearMap.lTensor V lam (u ⊗ₜ v)) = _
  rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

/-- **The contraction commutes with the modes of the vectors `a ⊗ 1` of the first factor.** -/
theorem rightContract_prod_inl (a : V) (n : ℤ) (t : V ⊗[K] W) :
    rightContract lam (prod (𝕜 := K) n (a ⊗ₜ vac (𝕜 := K)) t) = prod (𝕜 := K) n a (rightContract lam t) := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => rw [tensor_prod_vac_right_tmul, rightContract_tmul, rightContract_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The contraction annihilates the images of a mode of a vector `1 ⊗ b` of the second factor**, if the functional
annihilates the images of this mode of `b`. -/
theorem rightContract_prod_inr {pb : Parity} {b : W} (hb : proj (𝕜 := K) pb b = b) (n : ℤ)
    (h : ∀ v, lam (prod (𝕜 := K) n b v) = 0) (t : V ⊗[K] W) :
    rightContract lam (prod (𝕜 := K) n (vac (𝕜 := K) ⊗ₜ b) t) = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    rw [← proj_add (𝕜 := K) u, TensorProduct.add_tmul, map_add, map_add,
      tensor_prod_vac_left_homog_tmul n hb (proj_self _ u), tensor_prod_vac_left_homog_tmul n hb (proj_self _ u),
      map_smul, map_smul, rightContract_tmul, rightContract_tmul, h]
    simp only [zero_smul, smul_zero, add_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

end Tensor

/-! ### The complex as a tensor product -/

section Complex

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The algebra of `𝔤𝔩(M+n|L)` with the letters of `ρ`**, the first factor of the complex: its operator products. -/
abbrev glExtOPE : LinearOPE K ((Row n I × Row n I) ⊕ J) :=
  (glOPE (rowParity (n := n) p) (Ψ - sdim K (rowParity (n := n) p)) 1).extend
    (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1)

/-- The current `E_x` of the complex is `E_x ⊗ 1` in the tensor product. -/
theorem complexExtTensor_hookCurr (x : Row n I × Row n I) :
    complexExtTensor q Ψ ρ (complexIncl q Ψ ρ (hookCurr p q Ψ x)) =
      Voa.gen (glExtOPE Ψ ρ) (.inl x) ⊗ₜ vac (𝕜 := K) := by
  rw [complexExtTensor_complexIncl, hookCurr, tensorInlHom_apply, superTensorHom_tmul, extendHom_gen,
    VertexAlgHom.map_vac]

/-- The ghosts of the complex are `1 ⊗ b_a` and `1 ⊗ c^a` in the tensor product. -/
theorem complexExtTensor_ghost (a : Pos I q ⊕ Pos I q) :
    complexExtTensor q Ψ ρ (complexIncl q Ψ ρ ((hookGhosts p q Ψ).φ a)) =
      vac (𝕜 := K) ⊗ₜ (ghostFields (posLie K p q)).φ a := by
  rw [complexExtTensor_complexIncl]
  change superTensorHom _ _ (tensorInrHom (𝕜 := K) _) = _
  rw [tensorInrHom_apply, superTensorHom_tmul, VertexAlgHom.map_vac]
  rfl

/-- The bilinears `b_j₍₋₁₎c^i` of the complex are `1 ⊗ b_j₍₋₁₎c^i` in the tensor product. -/
theorem complexExtTensor_E (j i : Pos I q) :
    complexExtTensor q Ψ ρ (complexIncl q Ψ ρ ((hookGhosts p q Ψ).E j i)) =
      vac (𝕜 := K) ⊗ₜ (ghostFields (posLie K p q)).E j i := by
  rw [GhostFields.E, VertexAlgHom.map_prod, VertexAlgHom.map_prod]
  change prod (𝕜 := K) (-1) (complexExtTensor q Ψ ρ (complexIncl q Ψ ρ ((hookGhosts p q Ψ).φ (.inr j))))
    (complexExtTensor q Ψ ρ (complexIncl q Ψ ρ ((hookGhosts p q Ψ).φ (.inl i)))) = _
  rw [complexExtTensor_ghost, complexExtTensor_ghost, ← tensorInrHom_apply, ← tensorInrHom_apply,
    ← VertexAlgHom.map_prod]
  rfl

/-- A combination `m` of the letters of the complex is `m ⊗ 1` in the tensor product. -/
theorem complexExtTensor_letterMap (u : J →₀ K) :
    complexExtTensor q Ψ ρ (letterMap (complexRep q Ψ ρ) u) =
      letterMap (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1) u ⊗ₜ vac (𝕜 := K) := by
  rw [letterMap, letterMap, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum,
    Finsupp.sum, Finsupp.sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, ← TensorProduct.smul_tmul']
  exact congrArg _ (letterTensorHom_letter _ _ j)

/-- **A mode of a hatted current after the contraction with a functional of the ghosts.** If the functional
annihilates the images of the mode `(m)` of the bilinears `b_j₍₋₁₎c^i`, then the mode `(m)` of the hatted current
`Ê_x = E_x ± ∑ b c` acts after the contraction as the mode of the current `E_x` of the first factor. -/
theorem rightContract_hat (lam : Pairs K (posLie K p q).ghostPar →ₗ[K] K) {m : ℤ}
    (hlam : ∀ (j i : Pos I q) v, lam (prod (𝕜 := K) m ((ghostFields (posLie K p q)).E j i) v) = 0)
    (x : Row n I × Row n I) (w : ComplexExt q Ψ ρ) :
    rightContract lam (complexExtTensor q Ψ ρ (prod (𝕜 := K) m (complexIncl q Ψ ρ (hat p q Ψ x)) w)) =
      prod (𝕜 := K) m (Voa.gen (glExtOPE Ψ ρ) (.inl x)) (rightContract lam (complexExtTensor q Ψ ρ w)) := by
  rw [VertexAlgHom.map_prod, hat]
  simp only [map_add, map_smul, map_sum, complexExtTensor_hookCurr, complexExtTensor_E, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, rightContract_prod_inl]
  rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    rw [rightContract_prod_inr lam ((ghostFields (posLie K p q)).E_par j i) m (hlam j i), smul_zero],
    smul_zero, add_zero]

/-- **The BRST operator without the character on the letters**: `Q₀ m = ∑_a c^a₍₋₁₎ (E_a m)`, the sum over the matrix
units `a ∈ 𝔪`. -/
theorem plainQ_letterMap (u : J →₀ K) : plainQ q Ψ ρ (letterMap (complexRep q Ψ ρ) u) =
    ∑ a : Pos I q, prod (𝕜 := K) (-1) ((complexExtGhosts q Ψ ρ).c a)
      (letterMap (complexRep q Ψ ρ) (ρ.op a.1 u)) := by
  have hK : ∀ (a : Pos I q) (m : ℕ), prod (𝕜 := K) (m : ℤ) ((plainExtMatter q Ψ ρ).K a)
      (letterMap (complexRep q Ψ ρ) u) = if m = 0 then letterMap (complexRep q Ψ ρ) (ρ.op a.1 u) else 0 :=
    fun a m => complexIncl_hookCurr_letterMap q Ψ ρ a.1 u m
  rw [plainQ, (plainExtMatter q Ψ ρ).Q_of_no_ghosts (fun a m => ghosts_letterMap q Ψ ρ (.inr a) u m)
    (fun a m => ghosts_letterMap q Ψ ρ (.inl a) u m) fun a m hm => by rw [hK, ite_eq_right (by omega)]]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h0 := hK a 0
  have h1 := hK a 1
  rw [Nat.cast_zero, ite_eq_left rfl] at h0
  rw [Nat.cast_one, ite_eq_right one_ne_zero] at h1
  rw [h0, h1, map_zero, add_zero]

/-! ### The coefficient of a ghost -/

/-- **The coefficient of the vacuum** in the algebra of the ghosts: a linear functional that is one on the vacuum and
zero on the images of the creation operators of the ghosts. -/
def ghostCounit : Pairs K (posLie K p q).ghostPar →ₗ[K] K :=
  (IsLie.exists_counit (pairOPE_isLie (R := K) (posLie K p q).ghostPar)).choose

/-- The coefficient of the vacuum is one on the vacuum. -/
theorem ghostCounit_vac : ghostCounit (K := K) (p := p) q (vac (𝕜 := K)) = 1 :=
  (IsLie.exists_counit (pairOPE_isLie (R := K) (posLie K p q).ghostPar)).choose_spec.1

/-- The coefficient of the vacuum vanishes on the images of the creation operators of the ghosts. -/
theorem ghostCounit_prod (x : Pos I q ⊕ Pos I q) {m : ℤ} (hm : m < 0) (v : Pairs K (posLie K p q).ghostPar) :
    ghostCounit (K := K) (p := p) q (prod (𝕜 := K) m (Voa.gen (pairOPE K (posLie K p q).ghostPar) x) v) = 0 := by
  rw [Voa.prod_gen]
  exact (IsLie.exists_counit (pairOPE_isLie (R := K) (posLie K p q).ghostPar)).choose_spec.2 x m v hm

/-- **The coefficient of the ghost `c^a₍₋₁₎`** in the algebra of the ghosts: `λ_a(v) = ε(b_a₍₀₎ v)`, where `ε` is the
coefficient of the vacuum. -/
def ghostCoeff (a : Pos I q) : Pairs K (posLie K p q).ghostPar →ₗ[K] K :=
  ghostCounit q ∘ₗ prod (𝕜 := K) 0 ((ghostFields (posLie K p q)).b a)

/-- `λ_a(c^d) = (-1)^{|a|} δ_{ad}`. -/
theorem ghostCoeff_c (a d : Pos I q) :
    ghostCoeff (K := K) q a ((ghostFields (posLie K p q)).c d) = if a = d then (posLie K p q).s d else 0 := by
  change ghostCounit q (prod (𝕜 := K) 0 _ _) = _
  rw [counit_b_c, ghostCounit_vac, mul_one]

/-- **`λ_a` vanishes on the images of the creation modes of the bilinears** `b_j₍₋₁₎c^i`. -/
theorem ghostCoeff_E (a j i : Pos I q) {m : ℤ} (hm : m < 0) (v : Pairs K (posLie K p q).ghostPar) :
    ghostCoeff (K := K) q a (prod (𝕜 := K) m ((ghostFields (posLie K p q)).E j i) v) = 0 :=
  counit_b_E (fun x _ v hm => ghostCounit_prod q x hm v) a j i hm v

/-- **The sign `(-1)^{|c^a||m_j|}`** on the basis vectors `m_j` of the representation: the sign of the exchange of the
ghost `c^a` with the letter `m_j`. -/
def ghostSign (a : Pos I q) : (J →₀ K) →ₗ[K] (J →₀ K) :=
  Finsupp.linearCombination K fun j => Finsupp.single j (Parity.koszulSign K ((posLie K p q).ghostPar a) (ρ.par j))

omit [Algebra ℚ K] in
/-- The coordinates of `ghostSign`: the coordinate of `m_j` is multiplied by `(-1)^{|c^a||m_j|}`. -/
theorem ghostSign_apply (a : Pos I q) (u : J →₀ K) (j : J) :
    ghostSign q ρ a u j = Parity.koszulSign K ((posLie K p q).ghostPar a) (ρ.par j) * u j := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, Finsupp.add_apply, hu, hv, Finsupp.add_apply, mul_add]
  | single i c =>
    rw [ghostSign, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h; simp [mul_comm]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h), mul_zero, mul_zero]

omit [Algebra ℚ K] in
/-- The signs are invertible. -/
theorem ghostSign_injective (a : Pos I q) : Function.Injective (ghostSign q ρ a) := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu => Finsupp.ext fun j => ?_
  have h := congrArg (fun w => Parity.koszulSign K ((posLie K p q).ghostPar a) (ρ.par j) * w j) hu
  simp only [ghostSign_apply, Finsupp.zero_apply, mul_zero, ← mul_assoc, Parity.koszulSign_mul_self, one_mul] at h
  exact h

/-- **The ghost `c^a₍₋₁₎` applied to a combination of the letters**, after the contraction with the coefficient of
`c^d₍₋₁₎`: the result is zero for `d ≠ a`, and for `d = a` it is the combination with the signs of the exchange of
`c^a` with the letters, times `(-1)^{|a|}`. -/
theorem rightContract_c_letterMap (a d : Pos I q) (w : J →₀ K) :
    rightContract (ghostCoeff q d) (complexExtTensor q Ψ ρ (prod (𝕜 := K) (-1) ((complexExtGhosts q Ψ ρ).c a)
      (letterMap (complexRep q Ψ ρ) w))) =
        (if d = a then (posLie K p q).s a else 0) •
          letterMap (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1) (ghostSign q ρ a w) := by
  have hc : complexExtTensor q Ψ ρ ((complexExtGhosts q Ψ ρ).c a) =
      vac (𝕜 := K) ⊗ₜ (ghostFields (posLie K p q)).c a := complexExtTensor_ghost q Ψ ρ (.inl a)
  rw [VertexAlgHom.map_prod, hc, complexExtTensor_letterMap]
  induction w using Finsupp.induction_linear with
  | zero => simp only [map_zero, TensorProduct.zero_tmul, smul_zero]
  | add u v hu hv => rw [map_add, TensorProduct.add_tmul, map_add, map_add, hu, hv, map_add, map_add, smul_add]
  | single j c =>
    have e1 : letterMap (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1) (Finsupp.single j c) =
        c • letterVec (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1) j := Finsupp.linearCombination_single _ _ _
    have e2 : ghostSign q ρ a (Finsupp.single j c) =
        c • Finsupp.single j (Parity.koszulSign K ((posLie K p q).ghostPar a) (ρ.par j)) :=
      Finsupp.linearCombination_single _ _ _
    have e3 : letterMap (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1)
        (Finsupp.single j (Parity.koszulSign K ((posLie K p q).ghostPar a) (ρ.par j))) =
          Parity.koszulSign K ((posLie K p q).ghostPar a) (ρ.par j) •
            letterVec (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1) j := Finsupp.linearCombination_single _ _ _
    -- the ghost passes the letter with the sign of the exchange
    rw [e1, e2, map_smul, e3, show (c • letterVec (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1) j) ⊗ₜ
      vac (𝕜 := K) = c • (letterVec (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1) j ⊗ₜ vac (𝕜 := K)) from
        (TensorProduct.smul_tmul' c _ _).symm, map_smul, map_smul,
      tensor_prod_vac_left_homog_tmul (-1) ((ghostFields (posLie K p q)).c_par a) (letterVec_homog _ j),
      prod_vac_neg_one, map_smul, rightContract_tmul, ghostCoeff_c, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    change c * Parity.koszulSign K _ (ρ.par j) * _ = _
    ring

/-! ### The map `Φ_a` -/

/-- **The map `Φ_a`**: the BRST operator without the character, followed by the coefficient of the ghost `c^a₍₋₁₎` in
the second factor of the complex. It maps the affine algebra of `𝔭` with letters to the algebra of `𝔤𝔩(M+n|L)` with
letters. -/
def plainCoeff (a : Pos I q) : NegExt q Ψ ρ →ₗ[K] (glExtOPE Ψ ρ).Voa :=
  rightContract (ghostCoeff q a) ∘ₗ (complexExtTensor q Ψ ρ).toLinearMap ∘ₗ plainQ q Ψ ρ ∘ₗ
    (toComplexExt q Ψ ρ).toLinearMap

/-- The image of a current of `𝔭` in the complex is the hatted current. -/
theorem toComplexExt_gen_inl (x : Neg I q) :
    toComplexExt q Ψ ρ (Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x)) =
      complexIncl q Ψ ρ (hat p q Ψ x.1) := by
  rw [gen_inl, toComplexExt_negIncl, Closed.toComplex_neg]
  exact congrArg _ (ite_eq_left x.2)

/-- **`Φ_a` commutes with the creation modes of the currents of the columns**, up to the sign `(-1)^{|x|}`. -/
theorem plainCoeff_op (a : Pos I q) {x : Neg I q} (hx : deg q x.1 = 0) {m : ℤ} (hm : m < 0) (v : NegExt q Ψ ρ) :
    plainCoeff q Ψ ρ a (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m v) =
      Parity.koszulSign K Parity.odd ((negOPE p q Ψ).par x) •
        Voa.op (glExtOPE Ψ ρ) (.inl x.1) m (plainCoeff q Ψ ρ a v) := by
  have hcol : col q x.1.1 = col q x.1.2 := by
    unfold deg at hx
    exact Fin.ext (by omega)
  have h1 : toComplexExt q Ψ ρ (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m v) =
      prod (𝕜 := K) m (complexIncl q Ψ ρ (toComplex p q Ψ (neg p q Ψ x.1.1 x.1.2))) (toComplexExt q Ψ ρ v) := by
    rw [← Voa.prod_gen, VertexAlgHom.map_prod, gen_inl, toComplexExt_negIncl]
  have h2 : toComplex p q Ψ (neg p q Ψ x.1.1 x.1.2) = hat p q Ψ x.1 := by
    rw [Closed.toComplex_neg]
    exact ite_eq_left x.2
  -- `Q₀` passes the hatted current, and the bilinears of the ghosts drop out in the contraction
  change rightContract (ghostCoeff q a) (complexExtTensor q Ψ ρ (plainQ q Ψ ρ (toComplexExt q Ψ ρ _))) = _
  rw [h1, plainQ_prod q Ψ ρ hcol, h2, map_smul, map_smul,
    rightContract_hat q Ψ ρ (ghostCoeff q a) (fun j i v => ghostCoeff_E q a j i hm v), ← Voa.prod_gen]
  rfl

/-- **`Φ_a` on the letters**: `Φ_a(m) = (-1)^{|a|} E_a m`, with the signs `ghostSign` of the letters. -/
theorem plainCoeff_letterMap (a : Pos I q) (u : J →₀ K) :
    plainCoeff q Ψ ρ a (letterMap (negRep q Ψ ρ) u) =
      (posLie K p q).s a • letterMap (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1)
        (ghostSign q ρ a (ρ.op a.1 u)) := by
  change rightContract (ghostCoeff q a) (complexExtTensor q Ψ ρ (plainQ q Ψ ρ (toComplexExt q Ψ ρ _))) = _
  rw [toComplexExt_letterMap, plainQ_letterMap, map_sum, map_sum]
  simp only [rightContract_c_letterMap, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The operator of a word of creation letters** in the algebra of `𝔤𝔩(M+n|L)` with the letters: the product of the
creation operators of the letters of the word. -/
def glWordOp (l : List ((Row n I × Row n I) × ℤ)) : Module.End K (glExtOPE Ψ ρ).Voa :=
  (l.map fun x => Voa.op (glExtOPE Ψ ρ) (.inl x.1) x.2).prod

omit [Algebra ℚ K] in
/-- The operator of a word of creation letters on the letter `m_i` is the word with the letter `m_i` at the end. -/
theorem glWordOp_letterVec (l : List ((Row n I × Row n I) × ℤ)) (i : J) :
    glWordOp Ψ ρ l (letterVec (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1) i) =
      lword (glExtOPE Ψ ρ) (weylLetters l i) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [glWordOp, List.map_cons, List.prod_cons, mul_apply_eq_comp, ← glWordOp, ih]
    rfl

/-- **The sign of a word of letters**: the product of the signs `(-1)^{|x|}` of its letters. -/
def columnWordSign (l : List (Neg I q × ℤ)) : K :=
  (l.map fun y => Parity.koszulSign K Parity.odd ((negOPE p q Ψ).par y.1)).prod

/-- **`Φ_a` on a word of creation letters of the currents of the columns**: `Φ_a(u v) = ± u Φ_a(v)`, with the
sign `columnWordSign` of the word. -/
theorem plainCoeff_negWordOp (a : Pos I q) {l : List (Neg I q × ℤ)} (hl : ∀ y ∈ l, deg q y.1.1 = 0 ∧ y.2 < 0)
    (v : NegExt q Ψ ρ) : plainCoeff q Ψ ρ a (negWordOp q Ψ ρ l v) =
      columnWordSign (p := p) q Ψ l • glWordOp Ψ ρ (l.map fun y => (y.1.1, y.2)) (plainCoeff q Ψ ρ a v) := by
  induction l with
  | nil => simp [negWordOp, glWordOp, columnWordSign]
  | cons y l ih =>
    obtain ⟨⟨h1, h2⟩, hl'⟩ := List.forall_mem_cons.mp hl
    rw [negWordOp_cons, plainCoeff_op q Ψ ρ a h1 h2, ih hl']
    simp only [glWordOp, columnWordSign, List.map_cons, List.prod_cons, mul_apply_eq_comp, map_smul, smul_smul]

/-! ### The letters of the twist -/

section Twist

variable (hq : (q : ℕ) = 0) {g : Fin n → ℕ}

/-- **The span `R₊M` of the images of the letters of the twist** `E_{u,r₀}₍₋ₘ₎`, `u ∈ I` even, `1 ≤ m ≤ g q`, in the
algebra of `𝔤𝔩(M+n|L)` with the letters. -/
def twistGlRange : Submodule K (glExtOPE Ψ ρ).Voa :=
  ⨆ j, LinearMap.range (Voa.op (glExtOPE Ψ ρ) (.inl (twistLetter (p := p) hq Ψ (g := g) j).1.1)
    (twistLetter hq Ψ j).2)

/-- The letters of the twist are currents of the first column. -/
theorem deg_twistLetter (j : Fin (twistData p q Ψ hq g).length) : deg q (twistLetter hq Ψ j).1.1 = 0 :=
  sub_self _

/-- **The contraction with `λ_a` maps `R₊C` into `R₊M`**: the hatted currents `Ê_{u,r₀}` act after the contraction by
their creation modes as the currents `E_{u,r₀}`. -/
theorem rightContract_mem_twistGlRange (a : Pos I q) {z : ComplexExt q Ψ ρ}
    (hz : z ∈ twistComplexRange hq Ψ (g := g) ρ) :
    rightContract (ghostCoeff q a) (complexExtTensor q Ψ ρ z) ∈ twistGlRange q Ψ ρ hq (g := g) := by
  refine Submodule.iSup_induction _ (motive := fun z => rightContract (ghostCoeff q a) (complexExtTensor q Ψ ρ z) ∈
    twistGlRange q Ψ ρ hq (g := g)) hz ?_ (by rw [map_zero, map_zero]; exact zero_mem _)
    fun x y hx hy => by rw [map_add, map_add]; exact add_mem hx hy
  rintro j _ ⟨w, rfl⟩
  rw [toComplexExt_gen_inl, rightContract_hat q Ψ ρ (ghostCoeff q a)
    (fun j' i v => ghostCoeff_E q a j' i (twistLetter_neg hq Ψ j) v), Voa.prod_gen]
  exact Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ _)

/-- **`Φ_a` maps `R₊V` into `R₊M`.** -/
theorem plainCoeff_mem_twistGlRange (a : Pos I q) {v : NegExt q Ψ ρ}
    (hv : v ∈ twistLetterRange hq Ψ (g := g) ρ) :
    plainCoeff q Ψ ρ a v ∈ twistGlRange q Ψ ρ hq (g := g) := by
  refine Submodule.iSup_induction _ (motive := fun v => plainCoeff q Ψ ρ a v ∈ twistGlRange q Ψ ρ hq (g := g))
    hv ?_ (by rw [map_zero]; exact zero_mem _) fun x y hx hy => by rw [map_add]; exact add_mem hx hy
  rintro j _ ⟨w, rfl⟩
  rw [plainCoeff_op q Ψ ρ a (deg_twistLetter q Ψ hq j) (twistLetter_neg hq Ψ j)]
  exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ _))

end Twist

end Complex

end W1Infinity.BRST.Hook
