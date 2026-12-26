import Juggler.Descent

namespace Juggler.Block457

private theorem checked1 : oddBlock 11 3743745 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3745793 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3747841 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3749889 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3743745 ≤ i) (hi : i < 3751937) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3747841
  ·
    by_cases cut1_2 : i < 3745793
    ·
      exact oddBlockSound 11 3743745 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3745793 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3749889
    ·
      exact oddBlockSound 11 3747841 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3749889 checked4 i (by omega) (by omega)

end Juggler.Block457
