import Juggler.Descent

namespace Juggler.Block347

private theorem checked1 : oddBlock 11 2842625 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2844673 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2846721 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2848769 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2842625 ≤ i) (hi : i < 2850817) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2846721
  ·
    by_cases cut1_2 : i < 2844673
    ·
      exact oddBlockSound 11 2842625 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2844673 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2848769
    ·
      exact oddBlockSound 11 2846721 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2848769 checked4 i (by omega) (by omega)

end Juggler.Block347
