import Juggler.Descent

namespace Juggler.Block299

private theorem checked1 : oddBlock 11 2449409 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2451457 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2453505 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2455553 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2449409 ≤ i) (hi : i < 2457601) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2453505
  ·
    by_cases cut1_2 : i < 2451457
    ·
      exact oddBlockSound 11 2449409 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2451457 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2455553
    ·
      exact oddBlockSound 11 2453505 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2455553 checked4 i (by omega) (by omega)

end Juggler.Block299
