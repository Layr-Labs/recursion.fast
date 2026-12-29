import RhsRecover
namespace ProjectedRow.Delivery
noncomputable section
def bigMap:Map .first:=defaultMap .first
def midMap:Map .middle :=
  ⟨2^29,2^29+2^21,2^29+2*2^21,2^29+6*2^21,
   by decide,by decide,by decide,by decide,by decide⟩
end
end ProjectedRow.Delivery
