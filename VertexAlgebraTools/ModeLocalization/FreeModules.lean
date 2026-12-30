module

public import VertexAlgebraTools.ModeLocalization.Fractions

/-!
# The twist of a module that is free over the polynomial algebra of one operator

Let `e` be an operator on a vector space `M`, and suppose that `M` is free over the polynomial algebra `R[e]`: there
are vectors `b i` such that the vectors `e^k (b i)`, `k ≥ 0`, form a basis of `M`. Then `T_e(M) = M[e⁻¹]/M` is the
space of the "negative powers" `e^{-k} (b i)`, `k ≥ 1`.

* `linearIndependent_twDiv_of_free`, `span_twDiv_of_free`, `Tw.basisOfFree`: **the classes `[b i / e^{k+1}]`,
  `k ≥ 0`, form a basis of `T_e(M)`.**
* `linearIndependent_twDiv_comm`, `span_twDiv_comm`: **the twist stays free over a commuting operator.** If `e'`
  commutes with `e` and the vectors `e^k e'^{k'} (b i)` form a basis of `M`, then the vectors
  `e'^{k'} [b i / e^{k+1}]` form a basis of `T_e(M)`, where `e'` acts on `T_e(M)` by its extension.

*Proof.* Every vector of `M[e⁻¹]` is a fraction `m/e^k`. Writing `m` in the basis, `[e^j (b i)/e^k]` is
`[b i/e^{k-j}]` for `j < k` and zero otherwise (`twDiv_pow_apply`): this gives the spanning. If a finite combination
of the classes is zero, then multiplication by a large power `e^K` gives a relation
`∑ c e^{l+K-k-1} (b i) = e^{l+K} m₀` in `M`. The coordinate of the right side at a basis vector `e^j (b i)` with
`j < l + K` is zero, because `e^{l+K}` shifts the exponents of the basis by `l + K`; the coordinates of the left side
are the coefficients `c`, so all `c` vanish. The extension of `e'` acts on the numerators (`twAct_twDiv_of_commute`),
so the second statement is the first one for the vectors `e'^{k'} (b i)`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.ModeLocalization

variable {R M : Type*} [Field R] [AddCommGroup M] [Module R M] {e : Module.End R M} {ι : Type*} {b : ι → M}

/-- The class of the fraction `0/e^k` is zero. -/
theorem twDiv_zero_left (k : ℕ) : twDiv e (0 : M) k = 0 := by
  rw [twDiv, locDiv, OreLocalization.zero_oreDiv, Submodule.Quotient.mk_zero]

/-- **The class of `e^j m / e^k`** is the class of `m / e^{k-j}` if `j < k`, and zero otherwise. -/
theorem twDiv_pow_apply (m : M) (j k : ℕ) :
    twDiv e ((e ^ j) m) k = if j < k then twDiv e m (k - j) else 0 := by
  split_ifs with h
  · have h1 := congrArg (Submodule.Quotient.mk (p := LinearMap.range (locOf e))) (locDiv_pow (e := e) m j (k - j))
    rwa [Nat.add_sub_cancel' h.le] at h1
  · obtain ⟨d, rfl⟩ : ∃ d, j = k + d := ⟨j - k, by omega⟩
    have h1 : twDiv e ((e ^ k) ((e ^ d) m)) (k + 0) = 0 := by
      rw [twDiv, locDiv_pow]
      exact twDiv_zero _
    rwa [pow_add, mul_apply_eq_comp]

/-- **The twist of a free module: linear independence.** -/
theorem linearIndependent_twDiv_of_free (hb : LinearIndependent R fun ki : ℕ × ι => (e ^ ki.1) (b ki.2))
    (hs : Submodule.span R (Set.range fun ki : ℕ × ι => (e ^ ki.1) (b ki.2)) = ⊤) :
    LinearIndependent R fun ki : ℕ × ι => twDiv e (b ki.2) (ki.1 + 1) := by
  classical
  obtain ⟨β, hβ⟩ : ∃ β : Module.Basis (ℕ × ι) R M, ∀ ki : ℕ × ι, (e ^ ki.1) (b ki.2) = β ki :=
    ⟨Module.Basis.mk hb hs.ge, fun ki => (Module.Basis.mk_apply hb hs.ge ki).symm⟩
  -- `e^t` shifts the exponents of the basis by `t`
  have hshift : ∀ (t : ℕ) (ki : ℕ × ι), ki.1 < t → ∀ m : M, β.coord ki ((e ^ t) m) = 0 := by
    intro t ki hki m
    have h : (β.coord ki) ∘ₗ (e ^ t) = 0 := by
      refine β.ext fun kj => ?_
      rw [LinearMap.comp_apply, ← hβ, ← mul_apply_eq_comp, ← pow_add, LinearMap.zero_apply,
        hβ (t + kj.1, kj.2), Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        ite_eq_right_iff]
      intro h
      rw [← h] at hki
      exact absurd hki (by simp)
    exact LinearMap.congr_fun h m
  rw [linearIndependent_iff']
  intro s g hg x hx
  -- clear the denominators with `e^K`
  set K := s.sup (fun y => y.1) + 1
  have hKy : ∀ y ∈ s, y.1 + 1 ≤ K := fun y hy => by
    have := Finset.le_sup (f := fun y : ℕ × ι => y.1) hy
    omega
  have h0 : ∑ y ∈ s, g y • locDiv e (b y.2) (y.1 + 1) ∈ LinearMap.range (locOf e) := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simp only [map_smul]
    exact hg
  obtain ⟨m₀, hm₀⟩ := h0
  have h1 := congrArg (locAct e (adNilSelf e ^ K)) hm₀
  have h2 : ∀ y ∈ s, locAct e (adNilSelf e ^ K) (g y • locDiv e (b y.2) (y.1 + 1)) =
      locOf e (g y • (e ^ (K - (y.1 + 1))) (b y.2)) := fun y hy => by
    rw [map_smul, map_smul]
    congr 1
    conv_lhs => rw [show K = (K - (y.1 + 1)) + (y.1 + 1) by have := hKy y hy; omega]
    exact locAct_pow_add_locDiv _ _ _
  rw [locAct_locOf, map_sum, Finset.sum_congr rfl h2, ← map_sum, ← sub_eq_zero, ← map_sub,
    locOf_eq_zero_iff] at h1
  obtain ⟨l, hl⟩ := h1
  rw [map_sub, sub_eq_zero] at hl
  -- the relation `e^{l+K} m₀ = ∑ g y • e^{l+K-y.1-1} (b y.2)` in `M`
  have hl2 : (e ^ (l + K)) m₀ = ∑ y ∈ s, g y • β (l + (K - (y.1 + 1)), y.2) := by
    rw [pow_add, mul_apply_eq_comp]
    refine hl.trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, ← mul_apply_eq_comp, ← pow_add, hβ (l + (K - (y.1 + 1)), y.2)]
  -- the coordinate at `(l + K - x.1 - 1, x.2)`: zero on the left, `g x` on the right
  have h3 := congrArg (β.coord (l + (K - (x.1 + 1)), x.2)) hl2
  rw [hshift (l + K) _ (by have := hKy x hx; simp only; omega), map_sum,
    Finset.sum_eq_single x (fun y hy hyx => by
      rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right_iff.mpr,
        smul_zero]
      intro h
      have h' := Prod.mk.inj h
      have hy1 := hKy y hy
      have hx1 := hKy x hx
      exact absurd (Prod.ext (by omega) h'.2) hyx) (fun h => absurd hx h),
    map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h3
  exact h3.symm

/-- **The twist of a free module: the classes span.** -/
theorem span_twDiv_of_free (hs : Submodule.span R (Set.range fun ki : ℕ × ι => (e ^ ki.1) (b ki.2)) = ⊤) :
    Submodule.span R (Set.range fun ki : ℕ × ι => twDiv e (b ki.2) (ki.1 + 1)) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨m, k, rfl⟩ := exists_locDiv w
  change twDiv e m k ∈ _
  have hm : m ∈ Submodule.span R (Set.range fun ki : ℕ × ι => (e ^ ki.1) (b ki.2)) := hs ▸ Submodule.mem_top
  -- `m ↦ [m/e^k]` is linear, and the classes of the basis vectors are classes `[b i/e^{k'}]` or zero
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j, i⟩, rfl⟩ := hx
    rw [twDiv_pow_apply]
    split_ifs with h
    · exact Submodule.subset_span ⟨(k - j - 1, i), by simp only [Nat.sub_add_cancel (show 1 ≤ k - j by omega)]⟩
    · exact Submodule.zero_mem _
  | zero => rw [twDiv_zero_left]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [twDiv_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [twDiv_smul]; exact Submodule.smul_mem _ c hx

/-- **The basis of the twist of a free module**: the classes `[b i / e^{k+1}]`. -/
def Tw.basisOfFree (hb : LinearIndependent R fun ki : ℕ × ι => (e ^ ki.1) (b ki.2))
    (hs : Submodule.span R (Set.range fun ki : ℕ × ι => (e ^ ki.1) (b ki.2)) = ⊤) : Module.Basis (ℕ × ι) R (Tw e) :=
  .mk (linearIndependent_twDiv_of_free hb hs) (span_twDiv_of_free hs).ge

/-- The vectors of the basis of the twist of a free module. -/
theorem Tw.basisOfFree_apply (hb : LinearIndependent R fun ki : ℕ × ι => (e ^ ki.1) (b ki.2))
    (hs : Submodule.span R (Set.range fun ki : ℕ × ι => (e ^ ki.1) (b ki.2)) = ⊤) (ki : ℕ × ι) :
    Tw.basisOfFree hb hs ki = twDiv e (b ki.2) (ki.1 + 1) := Module.Basis.mk_apply _ _ _

variable {e' : Module.End R M} (he' : Commute e e')

include he' in
/-- The powers of the extension of an operator that commutes with `e` act on the numerators of the classes. -/
theorem twAct_pow_twDiv_of_commute (j : ℕ) (m : M) (k : ℕ) :
    (twAct e ⟨e', mem_adNil_of_commute he'⟩ ^ j) (twDiv e m k) = twDiv e ((e' ^ j) m) k := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, twAct_twDiv_of_commute he', ← mul_apply_eq_comp, ← pow_succ']

include he' in
/-- **The twist stays free over a commuting operator: linear independence.** -/
theorem linearIndependent_twDiv_comm
    (hb : LinearIndependent R fun x : ℕ × ℕ × ι => (e ^ x.1) ((e' ^ x.2.1) (b x.2.2)))
    (hs : Submodule.span R (Set.range fun x : ℕ × ℕ × ι => (e ^ x.1) ((e' ^ x.2.1) (b x.2.2))) = ⊤) :
    LinearIndependent R fun x : ℕ × ℕ × ι =>
      (twAct e ⟨e', mem_adNil_of_commute he'⟩ ^ x.2.1) (twDiv e (b x.2.2) (x.1 + 1)) := by
  convert linearIndependent_twDiv_of_free (b := fun y : ℕ × ι => (e' ^ y.1) (b y.2)) hb hs using 1
  exact funext fun x => twAct_pow_twDiv_of_commute he' _ _ _

include he' in
/-- **The twist stays free over a commuting operator: the vectors span.** -/
theorem span_twDiv_comm
    (hs : Submodule.span R (Set.range fun x : ℕ × ℕ × ι => (e ^ x.1) ((e' ^ x.2.1) (b x.2.2))) = ⊤) :
    Submodule.span R (Set.range fun x : ℕ × ℕ × ι =>
      (twAct e ⟨e', mem_adNil_of_commute he'⟩ ^ x.2.1) (twDiv e (b x.2.2) (x.1 + 1))) = ⊤ := by
  convert span_twDiv_of_free (b := fun y : ℕ × ι => (e' ^ y.1) (b y.2)) hs using 3
  exact funext fun x => twAct_pow_twDiv_of_commute he' _ _ _

end VertexAlgebraTools.ModeLocalization
