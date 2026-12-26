import Juggler.Descent

namespace Juggler.Block283

private theorem checked1 : oddBlock 11 2318337 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2320385 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2322433 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2324481 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2318337 ≤ i) (hi : i < 2326529) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2322433
  ·
    by_cases cut1_2 : i < 2320385
    ·
      exact oddBlockSound 11 2318337 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2320385 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2324481
    ·
      exact oddBlockSound 11 2322433 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2324481 checked4 i (by omega) (by omega)

end Juggler.Block283
