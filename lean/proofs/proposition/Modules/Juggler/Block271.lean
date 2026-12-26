import Juggler.Descent

namespace Juggler.Block271

private theorem checked1 : oddBlock 11 2220033 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2222081 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2224129 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2226177 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2220033 ≤ i) (hi : i < 2228225) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2224129
  ·
    by_cases cut1_2 : i < 2222081
    ·
      exact oddBlockSound 11 2220033 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2222081 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2226177
    ·
      exact oddBlockSound 11 2224129 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2226177 checked4 i (by omega) (by omega)

end Juggler.Block271
