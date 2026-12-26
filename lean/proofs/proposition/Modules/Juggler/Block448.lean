import Juggler.Descent

namespace Juggler.Block448

private theorem checked1 : oddBlock 11 3670017 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3672065 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3674113 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3676161 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3670017 ≤ i) (hi : i < 3678209) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3674113
  ·
    by_cases cut1_2 : i < 3672065
    ·
      exact oddBlockSound 11 3670017 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3672065 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3676161
    ·
      exact oddBlockSound 11 3674113 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3676161 checked4 i (by omega) (by omega)

end Juggler.Block448
