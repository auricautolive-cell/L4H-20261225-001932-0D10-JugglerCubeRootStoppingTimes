import Juggler.Descent

namespace Juggler.Block317

private theorem checked1 : oddBlock 11 2596865 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2598913 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2600961 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2603009 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2596865 ≤ i) (hi : i < 2605057) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2600961
  ·
    by_cases cut1_2 : i < 2598913
    ·
      exact oddBlockSound 11 2596865 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2598913 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2603009
    ·
      exact oddBlockSound 11 2600961 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2603009 checked4 i (by omega) (by omega)

end Juggler.Block317
