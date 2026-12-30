module

public import VertexAlgebraTools.GeneralLinear.ChargeParity
public import VertexAlgebraTools.BRST.MatterEmbedding

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The cohomology in the ghost number zero is even

Consider the BRST complex for currents `X` of `𝔤𝔩(M|L)` on a matter algebra `A`. Let `N = ∑_{p(i) odd} X(E_ii)`
(`oddCharge X`), and suppose that `A` is spanned by eigenvectors of the zero mode `N₍₀₎` whose eigenvalue is an integer
with the parity of the vector. Then the cocycles of the ghost number zero, relative to a set `J` that contains the
matrix units `E_ii`, are even (`cocycles_even`). So the cohomology in the ghost number zero is even (`H_even`), that
is, it is a vertex algebra in the sense of `VertexAlgebra`. The same is true for the commutant of the currents
(`commutant_even`).

*Proof.* On the complex consider the operator `∑_{p(i) odd} J^tot(E_ii)₍₀₎ + num`, where `num` is the ghost number.
The auxiliary currents of `E_ij` have the eigenvalue `|i| - |j|`, the ghosts `b_ij` have the eigenvalue
`|i| - |j| - 1`, and `c_ij` has the eigenvalue `|j| - |i| + 1`, where `|i|` is `0` or `1`. In each case the parity of
the eigenvalue is the parity of the field. So the parity of a vector is the parity of the eigenvalue on the whole
complex. On relative cocycles of the ghost number zero the eigenvalue is zero.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.GeneralLinear

open VertexSuperAlgebra
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] {p : ι → Parity}
  {A : Type*} [AddCommGroup A] [Module 𝕜 A] [VertexSuperAlgebra 𝕜 A] {W : Type*} [AddCommGroup W] [Module 𝕜 W]
  [VertexSuperAlgebra 𝕜 W] {κ₁ κ₂ : InvariantForm (gl 𝕜 p)} {S : BRSTData κ₁ κ₂ W} {X : AffineCurrents κ₁ A}

/-! ### The total charge -/

/-- The vector whose zero mode is `∑_{p(i) odd} J^tot(E_ii)₍₀₎ + num`. -/
private def totCharge (S : BRSTData κ₁ κ₂ W) : W :=
  ∑ i, (oddDeg (p i) : 𝕜) • S.matter.tot (i, i) - S.F.numState

private theorem totCharge_apply (S : BRSTData κ₁ κ₂ W) (x : W) : prod (𝕜 := 𝕜) 0 (totCharge S) x =
    ∑ i, (oddDeg (p i) : 𝕜) • prod (𝕜 := 𝕜) 0 (S.matter.tot (i, i)) x + S.F.num x := by
  rw [totCharge, map_sub, LinearMap.sub_apply, prod_sum_left, sub_eq_add_neg]
  simp only [map_smul, LinearMap.smul_apply]
  rfl

private theorem totCharge_even (S : BRSTData κ₁ κ₂ W) :
    proj (𝕜 := 𝕜) Parity.even (totCharge S) = totCharge S := by
  rw [totCharge, map_sub, map_sum, S.F.numState_even]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := S.matter.tot_par (i, i)
  rw [show (gl 𝕜 p).par (i, i) = Parity.even from Parity.add_self _] at h
  rw [map_smul, h]

/-- The total currents on a vector without ghosts. -/
private theorem tot_apply (S : BRSTData κ₁ κ₂ W) {x : W} (hb : ∀ a (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (S.F.b a) x = 0)
    (hc : ∀ a (n : ℕ), prod (𝕜 := 𝕜) (n : ℤ) (S.F.c a) x = 0) (a : ι × ι) : prod (𝕜 := 𝕜) 0 (S.matter.tot a) x =
      prod (𝕜 := 𝕜) 0 (S.X₁.X a) x + prod (𝕜 := 𝕜) 0 (S.X₂.X a) x := by
  have h := S.F.J_eq_zero hb hc a 0
  rw [Nat.cast_zero] at h
  rw [MatterCurrents.tot, map_add, LinearMap.add_apply, h, add_zero, ← LinearMap.add_apply, ← map_add]
  rfl

/-- On vectors without ghosts and without auxiliary currents the total charge is the charge of the matter algebra. -/
private theorem totCharge_i (R : MatterEmbedding S X) (v : A) :
    prod (𝕜 := 𝕜) 0 (totCharge S) (R.i v) = R.i (prod (𝕜 := 𝕜) 0 (oddCharge X) v) := by
  rw [totCharge_apply, R.num_i, add_zero, oddCharge_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := R.x_i v (i, i) 0
  rw [Nat.cast_zero] at h
  rw [tot_apply S (R.b_i v) (R.c_i v), h, add_zero, map_smul, R.i.map_prod, ← R.X_eq]

omit [Algebra ℚ 𝕜] in
/-- The combination of the diagonal structure constants that belongs to the charge. -/
private theorem sum_f_diag (a c : ι × ι) :
    ∑ i, (oddDeg (p i) : 𝕜) * (gl 𝕜 p).f (i, i) a c = if a = c then (oddWt p a : 𝕜) else 0 := by
  simp only [f_diag]
  split_ifs
  · rw [← sum_oddDeg_diagWt]; push_cast; rfl
  · simp

/-- The charge of the auxiliary currents. -/
private theorem totCharge_X (S : BRSTData κ₁ κ₂ W) (a : ι × ι) :
    prod (𝕜 := 𝕜) 0 (totCharge S) (S.X₂.X a) = (oddWt p a : 𝕜) • S.X₂.X a := by
  have h : ∀ i, prod (𝕜 := 𝕜) 0 (S.matter.tot (i, i)) (S.X₂.X a) = (diagWt i a : 𝕜) • S.X₂.X a := fun i => by
    have h2 := S.h₁₂ (i, i) a 0
    rw [Nat.cast_zero] at h2
    rw [tot_apply S (fun e => S.b₂ e a) (fun e => S.c₂ e a), h2, zero_add, S.X₂.diag]
  rw [totCharge_apply, S.F.num_eq_zero (fun e => S.b₂ e a) (fun e => S.c₂ e a), add_zero, ← sum_oddDeg_diagWt]
  simp only [h, smul_smul, ← Finset.sum_smul, Int.cast_sum, Int.cast_mul]

/-- The charge of the ghosts `b`. -/
private theorem totCharge_b (S : BRSTData κ₁ κ₂ W) (a : ι × ι) :
    prod (𝕜 := 𝕜) 0 (totCharge S) (S.F.b a) = ((oddWt p a - 1 : ℤ) : 𝕜) • S.F.b a := by
  have h : ∀ i, prod (𝕜 := 𝕜) 0 (S.matter.tot (i, i)) (S.F.b a) = ∑ l, (gl 𝕜 p).f (i, i) a l • S.F.b l := fun i => by
    have h1 := S.F.J_b (i, i) a 0
    have h2 := super_prod_nonneg_symm (S.F.b_par a) (S.matter.par (i, i)) (S.matter.bK a (i, i)) 0
    rw [Nat.cast_zero] at h1 h2
    rw [MatterCurrents.tot, map_add, LinearMap.add_apply, h1, h2, zero_add, ite_eq_left rfl]
    exact (congrArg (· • _) (glSign_of_eq p rfl (i, i))).trans (one_smul _ _)
  rw [totCharge_apply, S.F.num_b]
  simp only [h, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_f_diag, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  push_cast
  module

/-- The charge of the ghosts `c`. -/
private theorem totCharge_c (S : BRSTData κ₁ κ₂ W) (a : ι × ι) :
    prod (𝕜 := 𝕜) 0 (totCharge S) (S.F.c a) = ((1 - oddWt p a : ℤ) : 𝕜) • S.F.c a := by
  have h : ∀ i, prod (𝕜 := 𝕜) 0 (S.matter.tot (i, i)) (S.F.c a) = -∑ l, (gl 𝕜 p).f (i, i) l a • S.F.c l := fun i => by
    have h1 := S.F.J_c (i, i) a 0
    have h2 := super_prod_nonneg_symm (S.F.c_par a) (S.matter.par (i, i)) (S.matter.cK a (i, i)) 0
    rw [Nat.cast_zero] at h1 h2
    rw [MatterCurrents.tot, map_add, LinearMap.add_apply, h1, h2, zero_add, ite_eq_left rfl,
      show (gl 𝕜 p).ε (i, i) a = 1 from glSign_of_eq p rfl a, neg_smul, one_smul]
  rw [totCharge_apply, S.F.num_c]
  simp only [h, smul_neg, Finset.smul_sum, smul_smul, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_f_diag, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  push_cast
  module

/-! ### The cohomology -/

variable (R : MatterEmbedding S X) (hA : ∀ v : A, v ∈ Submodule.span 𝕜 (chargedSet 𝕜 (oddCharge X)))

include R hA

/-- **The relative cocycles of the ghost number zero are even**, if the parity of the vectors of `A` is the parity of
their charge. -/
theorem cocycles_even {J : Set (ι × ι)} (hJ : ∀ i, (i, i) ∈ J) {x : W} (hx : x ∈ S.matter.cocycles J 0) :
    proj (𝕜 := 𝕜) Parity.odd x = 0 := by
  have hN := totCharge_even S
  -- the parity of every vector of the complex is the parity of its total charge
  have hW : ∀ x : W, x ∈ Submodule.span 𝕜 (chargedSet 𝕜 (totCharge S)) := by
    have htop : Submodule.span 𝕜 (chargedSet 𝕜 (totCharge S)) = ⊤ := by
      refine R.gen _ (fun v => ?_)
        (fun a m x hx => prod_mem_charged hN (Submodule.subset_span ⟨oddWt p a, ?_, ?_⟩) hx _)
        (fun a m x hx => prod_mem_charged hN (Submodule.subset_span ⟨oddWt p a - 1, ?_, ?_⟩) hx _)
        (fun a m x hx => prod_mem_charged hN (Submodule.subset_span ⟨1 - oddWt p a, ?_, ?_⟩) hx _)
      · have hle : Submodule.span 𝕜 (chargedSet 𝕜 (oddCharge X)) ≤
            (Submodule.span 𝕜 (chargedSet 𝕜 (totCharge S))).comap R.i.toLinearMap := by
          refine Submodule.span_le.mpr ?_
          rintro v ⟨n, hn, hv⟩
          refine Submodule.subset_span ⟨n, (R.i.map_proj _ _).symm.trans (congrArg R.i hn), ?_⟩
          exact (totCharge_i R v).trans ((congrArg R.i hv).trans (map_smul R.i _ _))
        exact hle (hA v)
      · rw [intPar_oddWt]; exact S.X₂.par a
      · exact totCharge_X S a
      · rw [sub_eq_add_neg, intPar_add, intPar_oddWt]; exact S.F.b_par a
      · exact totCharge_b S a
      · rw [show 1 - oddWt p a = oddWt p (a.2, a.1) + 1 by unfold oddWt; ring, intPar_add, intPar_oddWt,
          Parity.add_comm (p (a.2, a.1).1)]
        exact S.F.c_par a
      · exact totCharge_c S a
    exact fun x => htop ▸ Submodule.mem_top
  obtain ⟨h1, h2, -⟩ := S.matter.mem_cocycles.mp hx
  refine even_of_charge hN (hW x) ?_
  rw [totCharge_apply, h2, Int.cast_zero, zero_smul, add_zero]
  exact Finset.sum_eq_zero fun i _ => by rw [(S.matter.mem_Rel.mp h1 _ (hJ i)).2, smul_zero]

/-- **The relative cohomology in the ghost number zero is even.** -/
theorem H_even {J : Set (ι × ι)} (hJ : ∀ i, (i, i) ∈ J) (x : S.matter.H J 0) : proj (𝕜 := 𝕜) Parity.odd x = 0 := by
  obtain ⟨z, rfl⟩ := S.matter.cohomologyClass_surjective J x
  rw [← (S.matter.cohomologyClass J).map_proj,
    show proj (𝕜 := 𝕜) Parity.odd z = 0 from Subtype.ext (cocycles_even R hA hJ z.2), map_zero]

end VertexAlgebraTools.GeneralLinear
