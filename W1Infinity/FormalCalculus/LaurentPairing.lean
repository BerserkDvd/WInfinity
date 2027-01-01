module

public import VertexAlgebraTools.Series.LaurentOperators

/-!
# The residue pairing of vector-valued Laurent series

Take the coefficient of degree minus one in a product, using a bilinear
pairing of coefficients. A lower bound on each series makes every sum
finite. A twisted derivative moves to the other side with the opposite
exponent and a minus sign.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.FormalCalculus

open VertexAlgebraTools FormalCalculus Function

variable {K M N V : Type*} [CommRing K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [AddCommGroup V] [Module K V]
  (B : M →ₗ[K] N →ₗ[K] V)

local notation "L" => HahnSeries ℤ

private theorem finite_residue (f : L M) (g : L N) :
    HasFiniteSupport (fun i => B (f.coeff i) (g.coeff (-1-i))) := by
  obtain ⟨l, hl⟩ := exists_coeff_eq_zero f
  obtain ⟨k, hk⟩ := exists_coeff_eq_zero g
  refine (Set.finite_Icc l (-1-k)).subset fun i hi => ?_
  change B (f.coeff i) (g.coeff (-1-i)) ≠ 0 at hi
  exact ⟨le_of_not_gt fun he => hi (by rw [hl i he, map_zero, LinearMap.zero_apply]),
    le_of_not_gt fun he => hi (by rw [hk _ (by omega), map_zero])⟩

/-- The residue of the product in the pairing B. -/
def laurentPair : L M →ₗ[K] L N →ₗ[K] V where
  toFun f :=
    { toFun := fun g => ∑ᶠ i : ℤ, B (f.coeff i) (g.coeff (-1-i))
      map_add' := fun g h => by
        simp only [HahnSeries.coeff_add, map_add]
        exact finsum_add_distrib (finite_residue B f g) (finite_residue B f h)
      map_smul' := fun r g => by
        simp only [HahnSeries.coeff_smul, map_smul, RingHom.id_apply]
        exact (smul_finsum' r (finite_residue B f g)).symm }
  map_add' f h := by
    ext1 g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, HahnSeries.coeff_add, map_add, LinearMap.add_apply]
    exact finsum_add_distrib (finite_residue B f g) (finite_residue B h g)
  map_smul' r f := by
    ext1 g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, HahnSeries.coeff_smul, map_smul,
      LinearMap.smul_apply, RingHom.id_apply]
    exact (smul_finsum' r (finite_residue B f g)).symm

/-- The pairing is a finite sum of coefficient pairings. -/
theorem laurentPair_apply (f : L M) (g : L N) :
    laurentPair B f g = ∑ᶠ i : ℤ, B (f.coeff i) (g.coeff (-1-i)) := rfl

/-- Exchanging the series transposes the coefficient pairing. -/
theorem laurentPair_flip (f : L M) (g : L N) :
    laurentPair B.flip g f = laurentPair B f g := by
  rw [laurentPair_apply, laurentPair_apply, ← finsum_comp_equiv (Equiv.subLeft (-1 : ℤ))]
  exact finsum_congr fun i => by simp [Equiv.subLeft_apply]

/-- Nondegeneracy on coefficients detects a series. -/
theorem laurentPair_separates (h : ∀ x, (∀ y, B x y = 0) → x = 0)
    (f : L M) (hf : ∀ g, laurentPair B f g = 0) : f = 0 := by
  refine HahnSeries.ext (funext fun i => h _ fun y => ?_)
  have hh := hf (HahnSeries.single (-1-i) y)
  rw [laurentPair_apply, finsum_eq_single _ i] at hh
  · simpa using hh
  · intro j hj
    rw [HahnSeries.coeff_single_of_ne (by omega), map_zero]

/-- If `A` and `D` are adjoint for the pairing `B`, then applying them to all coefficients gives adjoint maps for the
residue pairing. -/
theorem laurentPair_mapCoeff {A : Module.End K M} {D : Module.End K N}
    (h : ∀ x y, B (A x) y = B x (D y)) (f : L M) (g : L N) :
    laurentPair B (mapCoeff A f) g = laurentPair B f (mapCoeff D g) := by
  rw [laurentPair_apply, laurentPair_apply]
  exact finsum_congr fun i => h _ _

/-- A power of the variable moves to the other argument. -/
theorem laurentPair_mulX (n : ℤ) (f : L M) (g : L N) :
    laurentPair B (mulX (R := K) n f) g = laurentPair B f (mulX (R := K) n g) := by
  rw [laurentPair_apply, laurentPair_apply, ← finsum_comp_equiv (Equiv.addRight n)]
  refine finsum_congr fun i => ?_
  simp only [show (Equiv.addRight n) i = i+n from rfl, coeff_mulX, add_sub_cancel_right, sub_add_eq_sub_sub]

/-- Integration by parts changes the sign of the exponent shift. -/
theorem laurentPair_derivX (s : K) (f : L M) (g : L N) :
    laurentPair B (derivX s f) g = laurentPair B f (-(derivX (-s) g)) := by
  rw [laurentPair_apply, laurentPair_apply, ← finsum_comp_equiv (Equiv.subRight (1:ℤ))]
  refine finsum_congr fun i => ?_
  simp only [Equiv.subRight_apply, coeff_derivX, HahnSeries.coeff_neg, map_smul,
    LinearMap.smul_apply, sub_add_cancel, ← neg_smul,
    show -1-(i-1) = -1-i+1 by omega]
  push_cast
  congr 1
  ring

private theorem pair_truncate (a : ℕ → Module.End K M)
    {f : L M} {g : L N} {l k : ℤ} (hl : ∀ i < l, f.coeff i = 0) (hk : ∀ i < k, g.coeff i = 0)
    (d : ℕ) (hd : -1 < l + k + d) :
    laurentPair B (seriesOp a f) g =
      ∑ m ∈ Finset.range d, laurentPair B (mulX (R := K) m (mapCoeff (a m) f)) g := by
  change _ = ∑ m ∈ Finset.range d, (laurentPair B).flip g (mulX (R := K) m (mapCoeff (a m) f))
  rw [← map_sum, LinearMap.flip_apply, laurentPair_apply, laurentPair_apply]
  refine finsum_congr fun i => ?_
  by_cases hi : -1-i < k
  · rw [hk _ hi, map_zero, map_zero]
  · rw [coeff_seriesOp _ hl (k := d) (by omega), HahnSeries.coeff_sum]
    rfl

/-- A power series of adjoint coefficients gives adjoint multiplication operators. -/
theorem laurentPair_seriesOp {a : ℕ → Module.End K M} {b : ℕ → Module.End K N}
    (h : ∀ m x y, B (a m x) y = B x (b m y)) (f : L M) (g : L N) :
    laurentPair B (seriesOp a f) g = laurentPair B f (seriesOp b g) := by
  obtain ⟨l, hl⟩ := exists_coeff_eq_zero f
  obtain ⟨k, hk⟩ := exists_coeff_eq_zero g
  let d := (-l-k).toNat
  rw [pair_truncate B a hl hk d (by omega), ← laurentPair_flip B f,
    pair_truncate B.flip b hk hl d (by omega)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [laurentPair_flip, laurentPair_mulX, laurentPair_mapCoeff B (h m), mapCoeff_mulX]

end W1Infinity.FormalCalculus
