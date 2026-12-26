import Juggler.Descent

namespace Juggler.Block084

private theorem checked1 : oddBlock 11 688129 = true := by decide +kernel
private theorem checked2 : oddBlock 11 690177 = true := by decide +kernel
private theorem checked3 : oddBlock 11 692225 = true := by decide +kernel
private theorem checked4 : oddBlock 11 694273 = true := by decide +kernel

theorem covered (i : Nat) (lo : 688129 ≤ i) (hi : i < 696321) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 692225
  ·
    by_cases cut1_2 : i < 690177
    ·
      exact oddBlockSound 11 688129 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 690177 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 694273
    ·
      exact oddBlockSound 11 692225 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 694273 checked4 i (by omega) (by omega)

end Juggler.Block084
