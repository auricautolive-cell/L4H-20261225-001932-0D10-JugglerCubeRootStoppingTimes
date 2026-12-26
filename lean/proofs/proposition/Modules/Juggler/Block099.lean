import Juggler.Descent

namespace Juggler.Block099

private theorem checked1 : oddBlock 11 811009 = true := by decide +kernel
private theorem checked2 : oddBlock 11 813057 = true := by decide +kernel
private theorem checked3 : oddBlock 11 815105 = true := by decide +kernel
private theorem checked4 : oddBlock 11 817153 = true := by decide +kernel

theorem covered (i : Nat) (lo : 811009 ≤ i) (hi : i < 819201) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 815105
  ·
    by_cases cut1_2 : i < 813057
    ·
      exact oddBlockSound 11 811009 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 813057 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 817153
    ·
      exact oddBlockSound 11 815105 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 817153 checked4 i (by omega) (by omega)

end Juggler.Block099
