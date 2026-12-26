import Juggler.Descent

namespace Juggler.Block459

private theorem checked1 : oddBlock 11 3760129 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3762177 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3764225 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3766273 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3760129 ≤ i) (hi : i < 3768321) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3764225
  ·
    by_cases cut1_2 : i < 3762177
    ·
      exact oddBlockSound 11 3760129 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3762177 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3766273
    ·
      exact oddBlockSound 11 3764225 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3766273 checked4 i (by omega) (by omega)

end Juggler.Block459
