import Juggler.Descent

namespace Juggler.Block354

private theorem checked1 : oddBlock 11 2899969 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2902017 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2904065 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2906113 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2899969 ≤ i) (hi : i < 2908161) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2904065
  ·
    by_cases cut1_2 : i < 2902017
    ·
      exact oddBlockSound 11 2899969 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2902017 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2906113
    ·
      exact oddBlockSound 11 2904065 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2906113 checked4 i (by omega) (by omega)

end Juggler.Block354
