import OMAStatements.S_mo_385605

-- Problem: The optimality of Kalman filtering
-- Upstream: statements/mo-385605.lean (declaration OMA.S_mo_385605.main)
-- Credit: @tyluh

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_385605.main := by
  intro n p Ω mΩ P _ x Y g hx hY hg hG
  set m := MeasurableSpace.comap Y inferInstance
  have hle : m ≤ mΩ := hY.comap_le
  set e := fun i => P[x i | m]
  set d := fun i ω => e i ω - g i (Y ω) with hd
  set b := fun i ω => x i ω - e i ω with hb
  have ce : ∀ i, MemLp (e i) 2 P := fun i => (hx i).condExp one_le_two
  have cd : ∀ i, MemLp (d i) 2 P := fun i => (ce i).sub (hG i)
  have cb : ∀ i, MemLp (b i) 2 P := fun i => (hx i).sub (ce i)
  have dm : ∀ i, StronglyMeasurable[m] (d i) := fun i =>
    stronglyMeasurable_condExp.sub ((hg i).comp (comap_measurable Y)).stronglyMeasurable
  have mi : ∀ {f h : Ω → ℝ}, MemLp f 2 P → MemLp h 2 P →
      Integrable (fun ω => f ω * h ω) P := fun hf hh => hf.integrable_mul hh
  have o : ∀ i j, ∫ ω, b i ω * d j ω ∂P = 0 := by
    intro i j
    have hp := condExp_mul_of_stronglyMeasurable_right (dm j) (mi (hx i) (cd j))
      ((hx i).integrable one_le_two)
    have h1 : ∫ ω, x i ω * d j ω ∂P = ∫ ω, e i ω * d j ω ∂P := by
      rw [← integral_condExp hle]
      exact integral_congr_ae hp
    have h2 : ∫ ω, b i ω * d j ω ∂P
        = ∫ ω, x i ω * d j ω ∂P - ∫ ω, e i ω * d j ω ∂P := by
      rw [← integral_sub (mi (hx i) (cd j)) (mi (ce i) (cd j))]
      congr 1
      funext ω
      simp only [hb]
      ring
    rw [h2, h1, sub_self]
  have k : ∀ i j, (∫ ω, (x i ω - g i (Y ω)) * (x j ω - g j (Y ω)) ∂P)
      - ∫ ω, (x i ω - (P[x i | m]) ω) * (x j ω - (P[x j | m]) ω) ∂P
      = ∫ ω, d i ω * d j ω ∂P := by
    intro i j
    show (∫ ω, (x i ω - g i (Y ω)) * (x j ω - g j (Y ω)) ∂P)
      - ∫ ω, b i ω * b j ω ∂P = ∫ ω, d i ω * d j ω ∂P
    have ex : (fun ω => (x i ω - g i (Y ω)) * (x j ω - g j (Y ω)))
        = fun ω => b i ω * b j ω + (b i ω * d j ω + b j ω * d i ω) + d i ω * d j ω := by
      funext ω; simp only [hb, hd]; ring
    have I1 : Integrable (fun ω => b i ω * b j ω) P := mi (cb i) (cb j)
    have I2 : Integrable (fun ω => b i ω * d j ω) P := mi (cb i) (cd j)
    have I3 : Integrable (fun ω => b j ω * d i ω) P := mi (cb j) (cd i)
    have I4 : Integrable (fun ω => d i ω * d j ω) P := mi (cd i) (cd j)
    have J1 : Integrable (fun ω => b i ω * b j ω + (b i ω * d j ω + b j ω * d i ω)) P :=
      I1.add (I2.add I3)
    have J2 : Integrable (fun ω => b i ω * d j ω + b j ω * d i ω) P := I2.add I3
    rw [ex, integral_add J1 I4, integral_add I1 J2, integral_add I2 I3, o i j, o j i]
    ring
  refine (congrArg _ (Matrix.ext fun i j => ?_)).mp
    (Matrix.posSemidef_gram ℝ fun i => (cd i).toLp (d i))
  simp only [Matrix.gram, Matrix.sub_apply, Matrix.of_apply, k, L2.inner_def]
  exact integral_congr_ae (by
    filter_upwards [(cd i).coeFn_toLp, (cd j).coeFn_toLp] with ω a b
    simp [a, b, mul_comm])
