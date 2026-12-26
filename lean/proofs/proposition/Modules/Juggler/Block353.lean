import Juggler.Descent

namespace Juggler.Block353

private theorem checked1 : oddBlock 11 2891777 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2893825 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2895873 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2897921 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2891777 ≤ i) (hi : i < 2899969) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2895873
  ·
    by_cases cut1_2 : i < 2893825
    ·
      exact oddBlockSound 11 2891777 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2893825 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2897921
    ·
      exact oddBlockSound 11 2895873 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2897921 checked4 i (by omega) (by omega)

end Juggler.Block353
