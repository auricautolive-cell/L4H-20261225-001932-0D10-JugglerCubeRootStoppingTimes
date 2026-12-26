import Juggler.Descent

namespace Juggler.Block438

private theorem checked1 : oddBlock 11 3588097 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3590145 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3592193 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3594241 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3588097 ≤ i) (hi : i < 3596289) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3592193
  ·
    by_cases cut1_2 : i < 3590145
    ·
      exact oddBlockSound 11 3588097 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3590145 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3594241
    ·
      exact oddBlockSound 11 3592193 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3594241 checked4 i (by omega) (by omega)

end Juggler.Block438
