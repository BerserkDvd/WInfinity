module

public import W1Infinity.BRST.Cohomology.Gl
public import W1Infinity.BRST.Sum

import W1Infinity.BRST.Cohomology.Quotient

/-!
# Charges that determine the parity, and the coset for `N = M`

Let `X` be currents of `𝔤𝔩(M|L)` in a vertex superalgebra `W`. The charge of a vector is its eigenvalue for the zero
mode of `N = ∑_{p(i) odd} X(E_ii)` (`oddCharge X`). In the matter algebras of this development every vector is a sum
of eigenvectors with integral charges, and the parity of an eigenvector is the parity of its charge. In other words,
every vector belongs to the span of `chargedSet R N`.

* `charged_of_generators`: this is true if `W` is the image of the vertex superalgebra of a list of operator products,
  and the zero modes of the currents `X(E_ii)` multiply the generators by integers such that the charge of every
  generator has the parity of the generator.
* `commutant_even`: then the commutant of the currents is even, because its vectors have the charge zero. So it is a
  vertex algebra in the sense of `VertexAlgebra`.
* `matterCurrents`, `matter_charged`: the example of the total currents in `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb`. The commutant is the
  coset `cornerCoset p Ψ` for `N = M`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology (Currents Form prod_sum_left)
open Cohomology.GlSuper (gl glForm glCurrents diagWt f_diag)
open scoped TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### Vectors whose parity is the parity of their charge -/

/-- The parity of an integer. -/
def intPar (n : ℤ) : Parity := if Even n then Parity.even else Parity.odd

/-- The parity of an integer is additive. -/
theorem intPar_add (m n : ℤ) : intPar (m + n) = intPar m + intPar n := by
  simp only [intPar, Int.even_add]
  by_cases h : Even m <;> by_cases h' : Even n <;> simp [h, h']

section Charged

variable {W : Type*} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]

variable (R) in
/-- The homogeneous eigenvectors of `N₍₀₎` whose eigenvalue is an integer with the parity of the vector. -/
def chargedSet (N : W) : Set W :=
  {x | ∃ n : ℤ, proj (𝕜 := R) (intPar n) x = x ∧ prod (𝕜 := R) 0 N x = (n : R) • x}

variable {N : W} (hN : proj (𝕜 := R) Parity.even N = N)

include hN

/-- The span of the vectors whose parity is the parity of their charge is closed under all products. -/
theorem prod_mem_charged {x y : W} (hx : x ∈ Submodule.span R (chargedSet R N))
    (hy : y ∈ Submodule.span R (chargedSet R N)) (m : ℤ) :
    prod (𝕜 := R) m x y ∈ Submodule.span R (chargedSet R N) := by
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _ (prod (𝕜 := R) m) ?_ x y hx hy
  rintro x ⟨a, ha, ha'⟩ y ⟨b, hb, hb'⟩
  refine Submodule.subset_span ⟨a + b, ?_, ?_⟩
  · rw [intPar_add]; exact isHomog_prod _ ha hb
  · have e := prod_zero_deriv (𝕜 := R) y m hN ha
    rw [e, Parity.koszulSign_even_left, one_smul, ha', hb', map_smul, map_smul, LinearMap.smul_apply, Int.cast_add,
      add_smul]

/-- A vector of charge zero is even. -/
theorem even_of_charge {w : W} (hw : w ∈ Submodule.span R (chargedSet R N)) (h0 : prod (𝕜 := R) 0 N w = 0) :
    proj (𝕜 := R) Parity.odd w = 0 := by
  -- the odd part of `w` is a combination of eigenvectors with odd charges, and it has the charge zero
  have h1 : proj (𝕜 := R) Parity.odd w ∈
      Submodule.span R {x : W | ∃ n : ℤ, n ≠ 0 ∧ prod (𝕜 := R) 0 N x = (n : R) • x} := by
    clear h0
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, hn, hn'⟩ := hx
      by_cases h : Even n
      · rw [intPar, ite_eq_left h] at hn
        rw [proj_eq_zero_of_homog (by decide) hn]
        exact zero_mem _
      · rw [intPar, ite_eq_right h] at hn
        rw [hn]
        exact Submodule.subset_span ⟨n, fun h' => h (h' ▸ Even.zero), hn'⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  refine eq_zero_of_eigen (f := prod (𝕜 := R) 0 N) (c := 0) ?_ h1 ?_
  · rintro x ⟨n, hn, hx⟩
    exact ⟨n, by rw [zero_sub]; exact (isUnit_intCast hn).neg, hx⟩
  · rw [Cohomology.zeroMode_proj hN, Parity.even_add, h0, map_zero, zero_smul]

end Charged

/-! ### The charge of the currents of `𝔤𝔩(M|L)` -/

/-- The integer `0` or `1` with the given parity. -/
def oddDeg : Parity → ℤ
  | .even => 0
  | .odd => 1

section Currents

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {κ : Form (gl R p)} {W : Type*} [AddCommGroup W]
  [Module R W] [VertexSuperAlgebra R W] (X : Currents κ W)

/-- The charge `∑_{p(i) odd} X(E_ii)`. -/
def oddCharge : W := ∑ i, (oddDeg (p i) : R) • X.X (i, i)

/-- The charge is an even vector. -/
theorem oddCharge_even : proj (𝕜 := R) Parity.even (oddCharge X) = oddCharge X := by
  rw [oddCharge, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := X.par (i, i)
  rw [show (gl R p).par (i, i) = Parity.even from Parity.add_self _] at h
  rw [map_smul, h]

/-- The zero mode of the charge is `∑_{p(i) odd} X(E_ii)₍₀₎`. -/
theorem oddCharge_apply (w : W) :
    prod (𝕜 := R) 0 (oddCharge X) w = ∑ i, (oddDeg (p i) : R) • prod (𝕜 := R) 0 (X.X (i, i)) w := by
  simp only [oddCharge, prod_sum_left, map_smul, LinearMap.smul_apply]

/-- The zero mode of the current of `E_ii` multiplies the current of `E_kl` by `δ_ik - δ_il`. -/
theorem Cohomology.Currents.diag (i : I) (a : I × I) :
    prod (𝕜 := R) 0 (X.X (i, i)) (X.X a) = (diagWt i a : R) • X.X a := by
  rw [X.zero]
  simp only [f_diag, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable {X} in
/-- **The parity of the vectors is the parity of their charge.** Let `W` be the image of the vertex superalgebra of a
list `D` of operator products, let the zero mode of the current of `E_ii` multiply the generator `a` by the integer
`c i a`, and let the sum of the numbers `c i a` for the odd indices `i` have the parity of `a`. Then every vector is a
sum of homogeneous eigenvectors of the charge, and their eigenvalues have the parity of the vectors. -/
theorem charged_of_generators {G : Type*} {D : LinearOPE R G} {f : VertexAlgHom R D.Voa W}
    (hf : Function.Surjective f) (c : I → G → ℤ)
    (hc : ∀ i a, prod (𝕜 := R) 0 (X.X (i, i)) (f (Voa.gen D a)) = (c i a : R) • f (Voa.gen D a))
    (hp : ∀ a, intPar (∑ i, oddDeg (p i) * c i a) = D.par a) (w : W) :
    w ∈ Submodule.span R (chargedSet R (oddCharge X)) := by
  set S := Submodule.span R (chargedSet R (oddCharge X))
  have hgen : ∀ a, f (Voa.gen D a) ∈ S := fun a =>
    Submodule.subset_span ⟨∑ i, oddDeg (p i) * c i a, by rw [hp, ← f.map_proj, Voa.gen_homog], by
      simp only [oddCharge_apply, hc, smul_smul, ← Finset.sum_smul, ← Int.cast_mul, ← Int.cast_sum]⟩
  have h : S.comap f.toLinearMap = ⊤ := by
    refine Voa.eq_top_of_mem _ ?_ fun a m v hv => ?_
    · change f (vac (𝕜 := R)) ∈ S
      rw [f.map_vac]
      exact Submodule.subset_span ⟨0, proj_vac, by rw [prod_vac_nonneg 0 _ le_rfl, Int.cast_zero, zero_smul]⟩
    · change f (Voa.op D a m v) ∈ S
      rw [← Voa.prod_gen, f.map_prod]
      exact prod_mem_charged (oddCharge_even X) (hgen a) hv m
  obtain ⟨v, rfl⟩ := hf w
  exact (h ▸ Submodule.mem_top : v ∈ S.comap f.toLinearMap)

variable {X} in
/-- **The commutant of the currents is even**, if the parity of the vectors is the parity of their charge. -/
theorem commutant_even {w : W} (h : w ∈ Submodule.span R (chargedSet R (oddCharge X)))
    (hw : w ∈ (commutant R X.par).carrier) : proj (𝕜 := R) Parity.odd w = 0 := by
  refine even_of_charge (oddCharge_even X) h ?_
  rw [oddCharge_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [show prod (𝕜 := R) 0 (X.X (i, i)) w = 0 from mem_commutant.mp hw (i, i) 0, smul_zero]

end Currents

/-! ### The numbers `|i| - |j|` -/

section Weights

variable {I : Type*} (p : I → Parity)

/-- The number `|i| - |j|` for the matrix unit `E_ij`, where `|i|` is `0` for even and `1` for odd indices. -/
def oddWt (a : I × I) : ℤ := oddDeg (p a.1) - oddDeg (p a.2)

/-- The parity of the number `|i| - |j|` is the parity of the matrix unit. -/
theorem intPar_oddWt (a : I × I) : intPar (oddWt p a) = p a.1 + p a.2 := by
  unfold oddWt; cases p a.1 <;> cases p a.2 <;> decide

/-- The charge of the matrix unit `E_kl` is `|k| - |l|`. -/
theorem sum_oddDeg_diagWt [Fintype I] [DecidableEq I] (a : I × I) : ∑ i, oddDeg (p i) * diagWt i a = oddWt p a := by
  simp [diagWt, oddWt, mul_sub, Finset.sum_sub_distrib]

end Weights

/-! ### The coset for `N = M` -/

section Coset

variable {I : Type*} [DecidableEq I] [Fintype I] (p : I → Parity) (Ψ : R)

/-- **The total currents in `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb`**, for the BRST complex. Their level is `Ψ - 1`. -/
def matterCurrents : Currents (glForm R p (Ψ - 1 - sdim R p) 1) (Matter p Ψ) := glCurrents (totalCurrent_hasOPE p Ψ)

/-- The integers by which the zero mode of the total current of `E_ii` multiplies the generators `E_kl`, `x_k`, `y_k` of
`V^Ψ(𝔤𝔩(N|L)) ⊗ Sb`. -/
def matterDiag (i : I) : (I × I) ⊕ (I ⊕ I) → ℤ
  | .inl y => diagWt i y
  | .inr (.inl k) => if i = k then -1 else 0
  | .inr (.inr k) => if i = k then 1 else 0

/-- The zero mode of the total current of `E_ii` multiplies the generators by integers. -/
theorem totalCurrent_diag (i : I) (a : (I × I) ⊕ (I ⊕ I)) :
    prod (𝕜 := R) 0 (totalCurrent p Ψ (i, i)) (toTensor (glOPE p (Ψ - sdim R p) 1) (pairOPE R p) (Voa.gen _ a)) =
      (matterDiag i a : R) • toTensor (glOPE p (Ψ - sdim R p) 1) (pairOPE R p) (Voa.gen _ a) := by
  have hB := bilinear_homog (gen_hasOPE (pairOPE R p)) (i, i)
  rcases a with y | b
  · have h := (glCurrents (gen_hasOPE (glOPE p (Ψ - sdim R p) 1))).diag i y
    rw [toTensor_inl, totalCurrent, map_add, LinearMap.add_apply, CosetInvariants.tensor_prod_vac_right_tmul,
      CosetInvariants.tensor_prod_vac_left_homog_tmul _ hB (Voa.gen_homog _ y), prod_vac_nonneg _ _ le_rfl,
      TensorProduct.tmul_zero, smul_zero, add_zero]
    exact (congrArg (· ⊗ₜ[R] _) h).trans (TensorProduct.smul_tmul' _ _ _).symm
  · have hb : prod (𝕜 := R) 0 (bilinear R (Voa.gen (pairOPE R p)) (i, i)) (Voa.gen (pairOPE R p) b) =
        (matterDiag i (.inr b) : R) • Voa.gen (pairOPE R p) b := by
      rcases b with k | k
      · have h := bilinear_x (gen_hasOPE (pairOPE R p)) (i, i) k 0
        rw [Nat.cast_zero, Parity.add_self, Parity.koszulSign_even_left] at h
        refine h.trans ?_
        by_cases e : i = k
        · subst e; simp [matterDiag]
        · simp [matterDiag, e]
      · have h := bilinear_y (gen_hasOPE (pairOPE R p)) (i, i) k 0
        rw [Nat.cast_zero] at h
        refine h.trans ?_
        by_cases e : i = k
        · subst e; simp [matterDiag]
        · simp [matterDiag, e]
    rw [toTensor_inr, totalCurrent, map_add, LinearMap.add_apply, CosetInvariants.tensor_prod_vac_right_tmul,
      prod_vac_nonneg _ _ le_rfl, TensorProduct.zero_tmul, zero_add,
      CosetInvariants.tensor_prod_vac_left_homog_tmul _ hB proj_vac, Parity.koszulSign_even_right, one_smul, hb,
      TensorProduct.tmul_smul]

/-- In `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb` the parity of a vector is the parity of its charge. -/
theorem matter_charged (w : Matter p Ψ) : w ∈ Submodule.span R (chargedSet R (oddCharge (matterCurrents p Ψ))) := by
  refine charged_of_generators (tensorEquiv _ _).surjective matterDiag (totalCurrent_diag p Ψ) ?_ w
  rintro (y | k | k)
  · exact (congrArg intPar (sum_oddDeg_diagWt p y)).trans (intPar_oddWt p y)
  · have h : ∑ i, oddDeg (p i) * matterDiag i (.inr (.inl k)) = -oddDeg (p k) := by simp [matterDiag]
    exact (congrArg intPar h).trans (show intPar (-oddDeg (p k)) = p k by cases p k <;> decide)
  · have h : ∑ i, oddDeg (p i) * matterDiag i (.inr (.inr k)) = oddDeg (p k) := by simp [matterDiag]
    exact (congrArg intPar h).trans (show intPar (oddDeg (p k)) = p k by cases p k <;> decide)

/-- **The coset for `N = M` is a vertex algebra**: it is even. -/
instance : VertexAlgebra R (cornerCoset p Ψ).carrier where
  odd_eq_zero a := Subtype.ext (commutant_even (matter_charged p Ψ a.1) a.2)

end Coset

end W1Infinity.BRST
