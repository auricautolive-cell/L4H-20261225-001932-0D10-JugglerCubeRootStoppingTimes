import Juggler.Descent

namespace Juggler.Block291

private theorem checked1 : oddBlock 11 2383873 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2385921 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2387969 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2390017 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2383873 ≤ i) (hi : i < 2392065) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2387969
  ·
    by_cases cut1_2 : i < 2385921
    ·
      exact oddBlockSound 11 2383873 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2385921 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2390017
    ·
      exact oddBlockSound 11 2387969 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2390017 checked4 i (by omega) (by omega)

end Juggler.Block291
