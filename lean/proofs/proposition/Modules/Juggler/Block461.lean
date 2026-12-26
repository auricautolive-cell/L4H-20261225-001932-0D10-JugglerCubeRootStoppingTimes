import Juggler.Descent

namespace Juggler.Block461

private theorem checked1 : oddBlock 11 3776513 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3778561 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3780609 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3782657 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3776513 ≤ i) (hi : i < 3784705) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3780609
  ·
    by_cases cut1_2 : i < 3778561
    ·
      exact oddBlockSound 11 3776513 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3778561 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3782657
    ·
      exact oddBlockSound 11 3780609 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3782657 checked4 i (by omega) (by omega)

end Juggler.Block461
