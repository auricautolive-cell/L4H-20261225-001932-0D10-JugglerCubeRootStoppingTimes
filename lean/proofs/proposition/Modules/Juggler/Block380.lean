import Juggler.Descent

namespace Juggler.Block380

private theorem checked1 : oddBlock 11 3112961 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3115009 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3117057 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3119105 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3112961 ≤ i) (hi : i < 3121153) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3117057
  ·
    by_cases cut1_2 : i < 3115009
    ·
      exact oddBlockSound 11 3112961 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3115009 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3119105
    ·
      exact oddBlockSound 11 3117057 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3119105 checked4 i (by omega) (by omega)

end Juggler.Block380
