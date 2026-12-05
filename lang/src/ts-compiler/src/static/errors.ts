import { Loc, dummyLoc, isBuiltin } from '../srcloc';

export class StaticTypeError extends Error {
  public readonly loc: Loc;

  constructor(message: string, loc: Loc = dummyLoc) {
    const prefix = isBuiltin(loc) ? '' : `${loc.format(true)}: `;
    super(`${prefix}${message}`);
    this.name = 'StaticTypeError';
    this.loc = loc;
  }
}
