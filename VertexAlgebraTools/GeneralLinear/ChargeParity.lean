module

public import VertexAlgebraTools.GeneralLinear.Definition

import VertexAlgebraTools.Constructions.SuperQuotients
import VertexAlgebraTools.OperatorProducts.ConformalWeights

/-!
# Charges that determine the parity

Let `X` be currents of `𝔤𝔩(M|L)` in a vertex superalgebra `W`. The charge of a vector is its eigenvalue for the zero
mode of `N = ∑_{p(i) odd} X(E_ii)` (`oddCharge X`). Often every vector is a sum of eigenvectors with integral charges,
and the parity of an eigenvector is the parity of its charge. In other words, every vector belongs to the span of
`chargedSet R N`.

* `charged_of_generators`: this is true if `W` is the image of the vertex superalgebra of a list of operator products,
  and the zero modes of the currents `X(E_ii)` multiply the generators by integers such that the charge of every
  generator has the parity of the generator.
* `commutant_even`: then the commutant of the currents is even, because its vectors have the charge zero. So it is a
  vertex algebra in the sense of `VertexAlgebra`.
* `oddWt`, `sum_oddDeg_diagWt`: the charge of the current of the matrix unit `E_kl` is `|k| - |l|`, where `|k|` is `0`
  for even and `1` for odd `k`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE
open GeneralLinear (gl diagWt f_diag)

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
    exact ⟨n, by rw [zero_sub]; exact (isUnit_intCast _ hn).neg, hx⟩
  · rw [VertexAlgebraTools.zeroMode_proj hN, Parity.even_add, h0, map_zero, zero_smul]

end Charged

/-! ### The charge of the currents of `𝔤𝔩(M|L)` -/

/-- The integer `0` or `1` with the given parity. -/
def oddDeg : Parity → ℤ
  | .even => 0
  | .odd => 1

section Currents

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {κ : InvariantForm (gl R p)} {W : Type*}
  [AddCommGroup W]
  [Module R W] [VertexSuperAlgebra R W] (X : AffineCurrents κ W)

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
theorem AffineCurrents.diag (i : I) (a : I × I) :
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

end VertexAlgebraTools
